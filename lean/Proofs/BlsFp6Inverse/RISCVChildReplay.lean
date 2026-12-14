import Proofs.BlsFp6Inverse.RISCVNative
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsFp6Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.BlsFp6Mul.RISCV64 (view restore_replay)
open Crypto.BlsFp2SquareStandard.RISCV64 (Path)

private theorem square_at {origin child : CPU}
    (taken : child.pc = (anchor origin riscvSquareDelta).pc)
    (i : Crypto.BlsFp2SquareStandard.RISCV64.Image) :
    i.addr child = (Image.square i).address origin := by
  cases i <;> simp only [Crypto.BlsFp2SquareStandard.RISCV64.Image.addr, Image.address, taken]

theorem restore_square {base : Addr} (c : Invocation base) {child small output : CPU}
    {events : List (List Access)} {borrow : BorrowScope}
    (path : Path child small events output)
    (taken : child.pc = (anchor c.cpu riscvSquareDelta).pc)
    (actual : CPU) (same : small = view borrow actual) (ctx : Context c actual) :
    ∃ out, Native c actual events out ∧ output = view borrow out ∧ Context c out ∧
      ∀ p, ¬borrow.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, same, ctx, fun _ _ => rfl⟩
  | segment i one _ ih =>
    obtain ⟨mid, replay, viewMid, keepFirst⟩ := restore_replay one actual same
    have located : Replay (Image.square i).bytes ((Image.square i).address c.cpu) actual _ mid :=
      square_at taken i ▸ replay
    obtain ⟨out, tail, viewOut, ctxOut, keepLast⟩ := ih mid viewMid (ctx.advance located)
    exact ⟨out, .append (.segment ctx (by intro _ h; cases h) located) tail, viewOut, ctxOut,
      fun p away => (keepLast p away).trans (keepFirst p away)⟩

theorem add_at {origin child : CPU}
    (taken : child.pc = (anchor origin riscvAddDelta).pc)
    (i : Crypto.BlsFp2AddStandard.RISCV64.ImageId) :
    i.addr child = (Image.add i).address origin := by
  cases i <;> simp only [Crypto.BlsFp2AddStandard.RISCV64.ImageId.addr, Image.address, taken]

theorem restore_add {base : Addr} (c : Invocation base) {child small output : CPU}
    {events : List (List Access)} {borrow : BorrowScope}
    (path : Crypto.BlsFp2AddStandard.RISCV64.Path child small events output)
    (taken : child.pc = (anchor c.cpu riscvAddDelta).pc)
    (actual : CPU) (same : small = view borrow actual) (ctx : Context c actual) :
    ∃ out, Native c actual events out ∧ output = view borrow out ∧ Context c out ∧
      ∀ p, ¬borrow.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, same, ctx, fun _ _ => rfl⟩
  | segment i one _ ih =>
    obtain ⟨mid, replay, viewMid, keepFirst⟩ := restore_replay one actual same
    have located : Replay (Image.add i).bytes ((Image.add i).address c.cpu) actual _ mid :=
      add_at taken i ▸ replay
    obtain ⟨out, tail, viewOut, ctxOut, keepLast⟩ := ih mid viewMid (ctx.advance located)
    exact ⟨out, .append (.segment ctx (by intro _ h; cases h) located) tail, viewOut, ctxOut,
      fun p away => (keepLast p away).trans (keepFirst p away)⟩

theorem subtract_at {origin child : CPU}
    (taken : child.pc = (anchor origin riscvSubDelta).pc)
    (i : Crypto.BlsFp2SubStandard.RISCV64.ImageId) :
    i.addr child = (Image.subtract i).address origin := by
  cases i <;> simp only [Crypto.BlsFp2SubStandard.RISCV64.ImageId.addr, Image.address, taken]

theorem restore_subtract {base : Addr} (c : Invocation base) {child small output : CPU}
    {events : List (List Access)} {borrow : BorrowScope}
    (path : Crypto.BlsFp2SubStandard.RISCV64.Path child small events output)
    (taken : child.pc = (anchor c.cpu riscvSubDelta).pc)
    (actual : CPU) (same : small = view borrow actual) (ctx : Context c actual) :
    ∃ out, Native c actual events out ∧ output = view borrow out ∧ Context c out ∧
      ∀ p, ¬borrow.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, same, ctx, fun _ _ => rfl⟩
  | segment i one _ ih =>
    obtain ⟨mid, replay, viewMid, keepFirst⟩ := restore_replay one actual same
    have located : Replay (Image.subtract i).bytes ((Image.subtract i).address c.cpu) actual _ mid :=
      subtract_at taken i ▸ replay
    obtain ⟨out, tail, viewOut, ctxOut, keepLast⟩ := ih mid viewMid (ctx.advance located)
    exact ⟨out, .append (.segment ctx (by intro _ h; cases h) located) tail, viewOut, ctxOut,
      fun p away => (keepLast p away).trans (keepFirst p away)⟩

theorem nonresidue_at {origin child : CPU}
    (taken : child.pc = (anchor origin riscvNonresidueDelta).pc)
    (i : Crypto.BlsFp2MulNrStandard.RISCV64.ImageId) :
    i.addr child = (Image.nonresidue i).address origin := by
  cases i <;> simp only [Crypto.BlsFp2MulNrStandard.RISCV64.ImageId.addr, Image.address, taken]

theorem restore_nonresidue {base : Addr} (c : Invocation base) {child small output : CPU}
    {events : List (List Access)} {borrow : BorrowScope}
    (path : Crypto.BlsFp2MulNrStandard.RISCV64.Path child small events output)
    (taken : child.pc = (anchor c.cpu riscvNonresidueDelta).pc)
    (actual : CPU) (same : small = view borrow actual) (ctx : Context c actual) :
    ∃ out, Native c actual events out ∧ output = view borrow out ∧ Context c out ∧
      ∀ p, ¬borrow.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, same, ctx, fun _ _ => rfl⟩
  | segment i one _ ih =>
    obtain ⟨mid, replay, viewMid, keepFirst⟩ := restore_replay one actual same
    have located : Replay (Image.nonresidue i).bytes ((Image.nonresidue i).address c.cpu) actual _ mid :=
      nonresidue_at taken i ▸ replay
    obtain ⟨out, tail, viewOut, ctxOut, keepLast⟩ := ih mid viewMid (ctx.advance located)
    exact ⟨out, .append (.segment ctx (by intro _ h; cases h) located) tail, viewOut, ctxOut,
      fun p away => (keepLast p away).trans (keepFirst p away)⟩

theorem multiply_at {origin child : CPU}
    (taken : child.pc = (anchor origin riscvMulDelta).pc)
    (i : Crypto.BlsFp2MulStandard.RISCV64.Image) :
    i.addr child = (Image.multiply i).address origin := by
  cases i <;> simp only [Crypto.BlsFp2MulStandard.RISCV64.Image.addr, Image.address, taken]

theorem restore_multiply {base : Addr} (c : Invocation base) {child small output : CPU}
    {events : List (List Access)} {borrow : BorrowScope}
    (path : Crypto.BlsFp2MulStandard.RISCV64.Path child small events output)
    (taken : child.pc = (anchor c.cpu riscvMulDelta).pc)
    (actual : CPU) (same : small = view borrow actual) (ctx : Context c actual) :
    ∃ out, Native c actual events out ∧ output = view borrow out ∧ Context c out ∧
      ∀ p, ¬borrow.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, same, ctx, fun _ _ => rfl⟩
  | segment i one _ ih =>
    obtain ⟨mid, replay, viewMid, keepFirst⟩ := restore_replay one actual same
    have located : Replay (Image.multiply i).bytes ((Image.multiply i).address c.cpu) actual _ mid :=
      multiply_at taken i ▸ replay
    obtain ⟨out, tail, viewOut, ctxOut, keepLast⟩ := ih mid viewMid (ctx.advance located)
    exact ⟨out, .append (.segment ctx (by intro _ h; cases h) located) tail, viewOut, ctxOut,
      fun p away => (keepLast p away).trans (keepFirst p away)⟩

end Crypto.BlsFp6Inverse.RISCV64
