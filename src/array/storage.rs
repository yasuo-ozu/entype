//! The storage behind an [`Array`](crate::array::Array): the trees that a
//! static number lays out as `[T; N]`, the boxed slice of a labeled number,
//! and how each number picks and builds its storage through
//! `sealed::Backing`.

use crate::algebra::*;
use crate::digits::{D0, D1, D2, D3, D4, D5, D6, D7};
use crate::nat::Static;
use crate::sealed::{TOKEN, Token};
#[cfg(feature = "alloc")]
use alloc::boxed::Box;
#[cfg(not(feature = "alloc"))]
use core::convert::Infallible;
use core::hash::Hash;
use core::hash::Hasher;
use core::mem::MaybeUninit;

/// Storage for a fixed count of elements of `T`. Each number picks and builds
/// its own.
///
/// - A static number stores its elements inline, in a tree of [`Halves`] and
///   [`Snoc`]. The tree is laid out as `[T; N]`.
/// - A labeled number stores them in a boxed slice, `Box<[T]>`.
///
/// Generic code cannot see that the storage of an array is `Clone` when `T`
/// is. So [`clone_cells`](Self::clone_cells), [`eq_cells`](Self::eq_cells)
/// and [`hash_cells`](Self::hash_cells) do those jobs.
///
/// [`Array`]: crate::array::Array
pub trait Cells<T>: Sized {
    /// The iterator that [`into_items`](Self::into_items) returns.
    type IntoItems: DoubleEndedIterator<Item = T>;

    /// Moves the elements out, in index order.
    fn into_items(self) -> Self::IntoItems;

    /// Moves the elements into a boxed slice, in index order. A boxed slice
    /// returns itself, unchanged.
    #[cfg(feature = "alloc")]
    fn into_boxed(self) -> Box<[T]> {
        self.into_items().collect()
    }

    /// The iterator that [`iter_mut`](Self::iter_mut) returns.
    type IterMut<'a>: DoubleEndedIterator<Item = &'a mut T>
    where
        Self: 'a,
        T: 'a;

    /// Iterates over the elements by mutable reference, in index order.
    fn iter_mut(&mut self) -> Self::IterMut<'_>;

    /// Returns a copy made by cloning each element.
    fn clone_cells(&self) -> Self
    where
        T: Clone;

    /// Returns `true` if both hold equal elements in the same order.
    fn eq_cells(&self, other: &Self) -> bool
    where
        T: PartialEq;

    /// Feeds the elements to `state`. Equal storage gives equal hashes.
    fn hash_cells<H: Hasher>(&self, state: &mut H)
    where
        T: Hash;
}

/// Storage for zero elements.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Empty<T>([T; 0]);

/// Storage for `2n` elements: a low half of `n`, then a high half of `n`.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Halves<S> {
    low: S,
    high: S,
}

/// Storage for the elements of `R`, then one more `T` at the end.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Snoc<R, T> {
    rest: R,
    last: T,
}

impl<T, R: Cells<T>> Cells<T> for Snoc<R, T> {
    type IntoItems = core::iter::Chain<R::IntoItems, core::iter::Once<T>>;

    fn into_items(self) -> Self::IntoItems {
        self.rest.into_items().chain(core::iter::once(self.last))
    }

    type IterMut<'a>
        = core::iter::Chain<R::IterMut<'a>, core::iter::Once<&'a mut T>>
    where
        Self: 'a,
        T: 'a;

    fn iter_mut(&mut self) -> Self::IterMut<'_> {
        self.rest.iter_mut().chain(core::iter::once(&mut self.last))
    }

    fn clone_cells(&self) -> Self
    where
        T: Clone,
    {
        Snoc {
            rest: self.rest.clone_cells(),
            last: self.last.clone(),
        }
    }

    fn eq_cells(&self, other: &Self) -> bool
    where
        T: PartialEq,
    {
        self.rest.eq_cells(&other.rest) && self.last == other.last
    }

    fn hash_cells<H: Hasher>(&self, state: &mut H)
    where
        T: Hash,
    {
        self.rest.hash_cells(state);
        self.last.hash(state);
    }
}

impl<T> Cells<T> for Empty<T> {
    type IntoItems = core::array::IntoIter<T, 0>;

    fn into_items(self) -> Self::IntoItems {
        self.0.into_iter()
    }

    type IterMut<'a>
        = core::iter::Empty<&'a mut T>
    where
        Self: 'a,
        T: 'a;

    fn iter_mut(&mut self) -> Self::IterMut<'_> {
        core::iter::empty()
    }

    fn clone_cells(&self) -> Self
    where
        T: Clone,
    {
        Empty([])
    }

    fn eq_cells(&self, _other: &Self) -> bool
    where
        T: PartialEq,
    {
        true
    }

    fn hash_cells<H: Hasher>(&self, _state: &mut H)
    where
        T: Hash,
    {
    }
}

/// Without `alloc`, the storage of an array of a labeled length. It cannot be
/// built, so no value of it exists: building such an array fails when the
/// code is built.
#[cfg(not(feature = "alloc"))]
pub struct Unallocated<T> {
    never: Infallible,
    marker: core::marker::PhantomData<T>,
}

#[cfg(not(feature = "alloc"))]
impl<T> Unallocated<T> {
    /// Any value at all: there is no `Unallocated` to call this on.
    pub(crate) fn absurd<U>(&self) -> U {
        match self.never {}
    }
}

#[cfg(not(feature = "alloc"))]
impl<T> Cells<T> for Unallocated<T> {
    type IntoItems = core::iter::Empty<T>;

    fn into_items(self) -> Self::IntoItems {
        match self.never {}
    }

    type IterMut<'a>
        = core::iter::Empty<&'a mut T>
    where
        Self: 'a,
        T: 'a;

    fn iter_mut(&mut self) -> Self::IterMut<'_> {
        match self.never {}
    }

    fn clone_cells(&self) -> Self
    where
        T: Clone,
    {
        match self.never {}
    }

    fn eq_cells(&self, _other: &Self) -> bool
    where
        T: PartialEq,
    {
        match self.never {}
    }

    fn hash_cells<H: Hasher>(&self, _state: &mut H)
    where
        T: Hash,
    {
        match self.never {}
    }
}

impl<T, S: Cells<T>> Cells<T> for Halves<S> {
    type IntoItems = core::iter::Chain<S::IntoItems, S::IntoItems>;

    fn into_items(self) -> Self::IntoItems {
        self.low.into_items().chain(self.high.into_items())
    }

    type IterMut<'a>
        = core::iter::Chain<S::IterMut<'a>, S::IterMut<'a>>
    where
        Self: 'a,
        T: 'a;

    fn iter_mut(&mut self) -> Self::IterMut<'_> {
        self.low.iter_mut().chain(self.high.iter_mut())
    }

    fn clone_cells(&self) -> Self
    where
        T: Clone,
    {
        Halves {
            low: self.low.clone_cells(),
            high: self.high.clone_cells(),
        }
    }

    fn eq_cells(&self, other: &Self) -> bool
    where
        T: PartialEq,
    {
        self.low.eq_cells(&other.low) && self.high.eq_cells(&other.high)
    }

    fn hash_cells<H: Hasher>(&self, state: &mut H)
    where
        T: Hash,
    {
        self.low.hash_cells(state);
        self.high.hash_cells(state);
    }
}

/// A boxed slice is the storage for a labeled length. It is one allocation of
/// exactly that length, with no spare capacity.
#[cfg(feature = "alloc")]
impl<T> Cells<T> for Box<[T]> {
    type IntoItems = alloc::vec::IntoIter<T>;

    fn into_items(self) -> Self::IntoItems {
        self.into_vec().into_iter()
    }

    fn into_boxed(self) -> Box<[T]> {
        self
    }

    type IterMut<'a>
        = core::slice::IterMut<'a, T>
    where
        Self: 'a,
        T: 'a;

    fn iter_mut(&mut self) -> Self::IterMut<'_> {
        <[T]>::iter_mut(self)
    }

    fn clone_cells(&self) -> Self
    where
        T: Clone,
    {
        self.clone()
    }

    fn eq_cells(&self, other: &Self) -> bool
    where
        T: PartialEq,
    {
        self == other
    }

    fn hash_cells<H: Hasher>(&self, state: &mut H)
    where
        T: Hash,
    {
        self.hash(state);
    }
}

// ---------------------------------------------------------------------------
// How a number stores an array's elements
// ---------------------------------------------------------------------------

/// Static storage read out as a type laid out as it is: the Rust array, or
/// the same storage of `MaybeUninit<T>`. A check when the code is built makes
/// sure the sizes agree.
///
/// # Safety
///
/// `U` is laid out as `S`, and the elements of `S` are valid in `U`. Static
/// storage is laid out as `[T; N]`: the digits' `elements_as_slice` says why.
#[allow(unsafe_code)]
#[inline(always)]
unsafe fn read_as<S, U>(storage: S) -> U {
    const {
        assert!(
            core::mem::size_of::<S>() == core::mem::size_of::<U>()
                && core::mem::align_of::<S>() == core::mem::align_of::<U>(),
            "the storage is not laid out as the type it is read as"
        );
    }
    let storage = core::mem::ManuallyDrop::new(storage);
    // SAFETY: the caller's promise. The storage is read once, and not dropped.
    unsafe { core::ptr::read((&*storage as *const S).cast::<U>()) }
}

impl crate::sealed::Backing for Z {
    type Repr<T> = Empty<T>;
    type Elements<T> = Empty<T>;

    #[cfg(feature = "alloc")]
    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn repr_into_std<T, const N: usize>(
        _: Token,
        storage: Empty<T>,
    ) -> Result<[T; N], Box<[T]>> {
        // SAFETY: `N` is zero, the caller's promise, and `Empty` is laid out
        // as `[T; 0]`.
        Ok(unsafe { read_as(storage) })
    }

    #[inline(always)]
    fn repr_into_uninit<T>(_: Token, _: Empty<T>) -> Empty<MaybeUninit<T>> {
        Empty([])
    }

    fn repr_from_fn<T>(self, _: Token, _: impl FnMut(usize) -> T) -> Empty<T> {
        Empty([])
    }

    #[allow(unsafe_code)]
    unsafe fn repr_dim<T>(_: Token, _: &Empty<T>) -> Self {
        Z
    }

    #[inline(always)]
    fn repr_as_elements<T>(_: Token, storage: &Empty<T>) -> &Empty<T> {
        storage
    }

    #[inline(always)]
    fn repr_as_elements_mut<T>(_: Token, storage: &mut Empty<T>) -> &mut Empty<T> {
        storage
    }

    #[inline(always)]
    fn elements_ptr<T>(_: Token, first: *const T, _: Self) -> *const Empty<T> {
        first.cast()
    }

    #[inline(always)]
    fn elements_ptr_mut<T>(_: Token, first: *mut T, _: Self) -> *mut Empty<T> {
        first.cast()
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn elements_dim<T>(_: Token, _: &Empty<T>) -> Self {
        Z
    }

    #[inline(always)]
    fn elements_as_slice<T>(_: Token, _: &Empty<T>) -> &[T] {
        &[]
    }

    #[inline(always)]
    fn elements_as_mut_slice<T>(_: Token, _: &mut Empty<T>) -> &mut [T] {
        &mut []
    }
}

/// Builds the storage for `n`, calling `f` with indices from `offset`.
fn repr_from_offset<N: crate::sealed::Backing, T>(
    n: N,
    offset: usize,
    f: &mut impl FnMut(usize) -> T,
) -> N::Repr<T> {
    n.repr_from_fn(TOKEN, |index| f(offset + index))
}

/// The first `len` elements written from `first`. Dropping it drops them, so a
/// panic part way through a write leaks nothing.
struct Written<T> {
    first: *mut T,
    len: usize,
}

impl<T> Drop for Written<T> {
    #[allow(unsafe_code)]
    fn drop(&mut self) {
        // SAFETY: the first `len` slots were written, and nothing else owns
        // them yet.
        unsafe {
            core::ptr::drop_in_place(core::ptr::slice_from_raw_parts_mut(self.first, self.len));
        }
    }
}

/// Writes `f(0)`, `f(1)`, … `f(len - 1)` to `first` and the slots after it.
///
/// # Safety
///
/// `first` must be valid for writes of `len` contiguous, aligned `T`s.
#[allow(unsafe_code)]
unsafe fn write_from_fn<T>(first: *mut T, len: usize, mut f: impl FnMut(usize) -> T) {
    let mut written = Written { first, len: 0 };
    for index in 0..len {
        let value = f(index);
        // SAFETY: `index < len`, so this slot is in what the caller gave.
        unsafe { first.add(index).write(value) };
        written.len += 1;
    }
    core::mem::forget(written);
}

// `Snoc<…Snoc<S, T>…, T>`, with one `Snoc` for each index listed after `;`.
macro_rules! snocs {
    ($inner:ty;) => { $inner };
    ($inner:ty; $first:literal $($rest:literal)*) => { snocs!(Snoc<$inner, T>; $($rest)*) };
}

// The length of the storage for `Dk<N>`, `8 * N::USIZE + k`, where `k` is the
// number of `extra` indices: an inline `const`, worked out when the code is
// built, so that a static number too large for a `usize` is a compile error
// here, as it is in `Static::USIZE`, and never a length that wraps.
macro_rules! digit_len {
    ($n:ident; $($extra:literal)*) => {
        const { 8 * $n::USIZE $(+ { let _ = $extra; 1 })* }
    };
}

// `Halves` three deep gives `8 * N::USIZE` slots, and `k` `Snoc`s add `k` more,
// so the storage for `Dk<N>` holds exactly `8 * N::USIZE + k` elements. Each
// digit lists the indices of its `k` extra slots, past the `8 * N::USIZE`.
macro_rules! digit_lengths {
    ($($digit:ident: [$($extra:literal)*]),* $(,)?) => {$(
        // No `$digit<N>: Static` bound: it would now imply this impl's own
        // trait, and rustc would then not see `Self::Repr` through the impl.
        impl<N: Static> crate::sealed::Backing for $digit<N> {
            type Repr<T> = snocs!(Halves<Halves<Halves<N::Repr<T>>>>; $($extra)*);
            type Elements<T> = Self::Repr<T>;

            #[cfg(feature = "alloc")]
            #[allow(unsafe_code)]
            #[inline(always)]
            unsafe fn repr_into_std<T, const LEN: usize>(
                _: Token,
                storage: Self::Repr<T>,
            ) -> Result<[T; LEN], Box<[T]>> {
                // SAFETY: `LEN` is this number, the caller's promise, and the
                // storage is laid out as `[T; LEN]`.
                Ok(unsafe { read_as(storage) })
            }

            #[allow(unsafe_code)]
            #[inline(always)]
            fn repr_into_uninit<T>(_: Token, storage: Self::Repr<T>) -> Self::Repr<MaybeUninit<T>> {
                // SAFETY: as for `elements_as_slice`, the storage of `T` is
                // laid out as `[T; LEN]`, and that of `MaybeUninit<T>` as
                // `[MaybeUninit<T>; LEN]`: the same, as `MaybeUninit<T>` has
                // the layout of `T`. Every `T` is a valid `MaybeUninit<T>`.
                unsafe { read_as(storage) }
            }

            #[inline(always)]
            fn repr_as_elements<T>(_: Token, storage: &Self::Repr<T>) -> &crate::sealed::Elements<Self, T> {
                storage
            }

            #[inline(always)]
            fn repr_as_elements_mut<T>(_: Token, storage: &mut Self::Repr<T>) -> &mut crate::sealed::Elements<Self, T> {
                storage
            }

            #[inline(always)]
            fn elements_ptr<T>(_: Token, first: *const T, _: Self) -> *const crate::sealed::Elements<Self, T> {
                first.cast()
            }

            #[inline(always)]
            fn elements_ptr_mut<T>(_: Token, first: *mut T, _: Self) -> *mut crate::sealed::Elements<Self, T> {
                first.cast()
            }

            #[allow(unsafe_code)]
            #[inline(always)]
            unsafe fn elements_dim<T>(_: Token, _: &crate::sealed::Elements<Self, T>) -> Self {
                Self::default()
            }

            fn repr_from_fn<T>(self, _: Token, mut f: impl FnMut(usize) -> T) -> Self::Repr<T> {
                // Fails to build if the length does not fit in a `usize`.
                let _: usize = digit_len!(N; $($extra)*);
                let width = N::USIZE;
                // Called in order 0 to 7: struct fields are built in the order
                // written.
                let mut part = |k: usize| repr_from_offset(N::default(), k * width, &mut f);
                let storage = Halves {
                    low: Halves {
                        low: Halves { low: part(0), high: part(1) },
                        high: Halves { low: part(2), high: part(3) },
                    },
                    high: Halves {
                        low: Halves { low: part(4), high: part(5) },
                        high: Halves { low: part(6), high: part(7) },
                    },
                };
                $(let storage = Snoc { rest: storage, last: f(8 * width + $extra) };)*
                storage
            }

            #[allow(unsafe_code)]
            #[inline(always)]
            unsafe fn repr_dim<T>(_: Token, _: &Self::Repr<T>) -> Self {
                Self::default()
            }

            #[allow(unsafe_code)]
            fn repr_write_from_fn<T>(
                self,
                _: Token,
                dst: &mut MaybeUninit<Self::Repr<T>>,
                f: impl FnMut(usize) -> T,
            ) -> &mut Self::Repr<T> {
                // SAFETY: as for `elements_as_slice`, this storage has the layout
                // of `[T; LEN]`, `LEN` being `8 * N::USIZE + k`, so its `LEN`
                // slots are in `dst`, and writing every one of them initializes
                // it.
                unsafe {
                    write_from_fn(dst.as_mut_ptr().cast::<T>(), digit_len!(N; $($extra)*), f);
                    dst.assume_init_mut()
                }
            }

            #[allow(unsafe_code)]
            #[inline(always)]
            fn elements_as_slice<T>(_: Token, storage: &crate::sealed::Elements<Self, T>) -> &[T] {
                // SAFETY: `Static` is sealed, so `N` is `Z` or a digit, and no
                // other crate can implement `Backing` for them: this storage is
                // built only from `Empty`, `Halves` and `Snoc`. Those are
                // `#[repr(C)]` with fields that are `T`s or such trees, so it
                // has the layout of `[T; LEN]`, `LEN` being `8 * N::USIZE + k`
                // (the `layout` tests check a few lengths), every element
                // initialized, in index order. `LEN` is worked out when the
                // code is built (see `digit_len!`), so it is the length the
                // storage has, never one that wrapped.
                unsafe {
                    core::slice::from_raw_parts(
                        (storage as *const Self::Repr<T>).cast::<T>(),
                        digit_len!(N; $($extra)*),
                    )
                }
            }

            #[allow(unsafe_code)]
            #[inline(always)]
            fn elements_as_mut_slice<T>(_: Token, storage: &mut crate::sealed::Elements<Self, T>) -> &mut [T] {
                // SAFETY: as for `elements_as_slice`, through a unique borrow.
                unsafe {
                    core::slice::from_raw_parts_mut(
                        (storage as *mut Self::Repr<T>).cast::<T>(),
                        digit_len!(N; $($extra)*),
                    )
                }
            }
        }
    )*};
}

digit_lengths! {
    D0: [],
    D1: [0],
    D2: [0 1],
    D3: [0 1 2],
    D4: [0 1 2 3],
    D5: [0 1 2 3 4],
    D6: [0 1 2 3 4 5],
    D7: [0 1 2 3 4 5 6],
}

/// The storage that the number `D` picks for elements of `T`.
pub(crate) type Repr<D, T> = <D as crate::sealed::Backing>::Repr<T>;

#[cfg(all(test, feature = "alloc"))]
mod layout {
    //! Tests for the `[T; N]` layout of static storage.

    use super::*;
    use crate::algebra::{U0, U1, U7, U8, U9, U16, U63, U64};
    use core::mem::{align_of, offset_of, size_of};

    /// An element with padding inside, to catch layout bugs.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    struct Padded(u8, u64);

    macro_rules! same_layout_as_array {
        ($n:ty, $len:expr, $($t:ty),+ $(,)?) => {$(
            assert_eq!(
                size_of::<Repr<$n, $t>>(),
                size_of::<[$t; $len]>(),
                "size of {} x {}", $len, stringify!($t),
            );
            assert_eq!(
                align_of::<Repr<$n, $t>>(),
                align_of::<[$t; $len]>(),
                "align of {} x {}", $len, stringify!($t),
            );
        )+};
    }

    #[test]
    fn static_storage_matches_a_rust_array() {
        // Across the octal boundaries, where the `Halves^3`/`Snoc^k` shape
        // changes, and across element types of differing size and alignment.
        same_layout_as_array!(U0, 0, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U1, 1, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U7, 7, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U8, 8, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U9, 9, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U16, 16, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U63, 63, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U64, 64, u8, u16, u32, u64, Padded);
    }

    #[test]
    fn the_fields_sit_where_the_induction_says() {
        // Size and alignment agreeing is necessary but not sufficient — the
        // elements also have to be in index order. These pin that, and can
        // only be written here because the fields are private.
        type H = Halves<Snoc<Empty<u32>, u32>>;
        assert_eq!(offset_of!(H, low), 0);
        assert_eq!(offset_of!(H, high), size_of::<Snoc<Empty<u32>, u32>>());

        type S = Snoc<Halves<Snoc<Empty<u16>, u16>>, u16>;
        assert_eq!(offset_of!(S, rest), 0);
        assert_eq!(
            offset_of!(S, last),
            size_of::<Halves<Snoc<Empty<u16>, u16>>>()
        );

        // And with an element whose alignment is larger than its first field.
        type P = Snoc<Snoc<Empty<Padded>, Padded>, Padded>;
        assert_eq!(
            offset_of!(P, last),
            size_of::<Snoc<Empty<Padded>, Padded>>()
        );
    }

    #[test]
    fn storage_length_matches_the_number() {
        use crate::algebra::{Prod, Sum, U2, U3, U4, U5, U15, U17, U31, U33};
        assert_eq!(size_of::<Repr<U0, u8>>(), 0);
        assert_eq!(size_of::<Repr<U1, u8>>(), 1);
        assert_eq!(size_of::<Repr<U2, u8>>(), 2);
        assert_eq!(size_of::<Repr<U3, u8>>(), 3);
        assert_eq!(size_of::<Repr<U4, u8>>(), 4);
        assert_eq!(size_of::<Repr<U5, u8>>(), 5);
        assert_eq!(size_of::<Repr<U7, u8>>(), 7);
        assert_eq!(size_of::<Repr<U8, u8>>(), 8);
        assert_eq!(size_of::<Repr<U9, u8>>(), 9);
        assert_eq!(size_of::<Repr<U15, u8>>(), 15);
        assert_eq!(size_of::<Repr<U16, u8>>(), 16);
        assert_eq!(size_of::<Repr<U17, u8>>(), 17);
        assert_eq!(size_of::<Repr<U31, u8>>(), 31);
        assert_eq!(size_of::<Repr<U33, u8>>(), 33);
        assert_eq!(size_of::<Repr<U64, u8>>(), 64);
        // And through the arithmetic, which is where a wrong `Repr` would
        // silently truncate a tensor product.
        assert_eq!(size_of::<Repr<Sum<U9, U7>, u8>>(), 16);
        assert_eq!(size_of::<Repr<Prod<U5, U5>, u8>>(), 25);
    }
}
