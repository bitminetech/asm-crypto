import Proofs.BlsSimpleSwu.RISCVLayout

set_option autoImplicit false
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Baseline (Region)
open Crypto.BlsFp2SquareStandard.RISCV64 (ReadWindow WriteWindow)
open Crypto.HMACSHA256 (regionSlice)

variable {base : Addr} {s : CPU}

theorem operand_window (c : Invocation base) (ctx : Context c.cpu s) (a : Operand) :
    ReadWindow (a.region (layout c.cpu)) s.mem := by
  intro off aligned inside
  exact read_region _ _ (a.valid (layout_valid c.toResources)) (operand_read c ctx a)
    _ _ inside (operand_aligned c a) aligned

theorem target_window (c : Invocation base) (ctx : Context c.cpu s) (i : Fin 9) :
    WriteWindow ((Operand.work i).region (layout c.cpu)) s.mem := by
  intro off aligned inside
  exact write_region _ _ (Operand.valid (layout_valid c.toResources) (.work i))
    (fun p hit => ctx.write p _ (c.writeFrame p (slot_inside c i hit)))
    _ _ inside (operand_aligned c (.work i)) aligned

theorem literal_window (c : Invocation base) (ctx : Context c.cpu s) (k : Literal) :
    ReadWindow (literalArea c.cpu k) s.mem := by
  intro off aligned inside
  exact read_region _ _ (c.literals k).extent (fun p hit => ctx.read p _ (c.readLiteral k p hit))
    _ _ inside (c.literals k).aligned aligned

theorem child_valid (c : Invocation base) (n : Nat) (size : n ≤ 1552) : (childArea c.cpu n).Valid :=
  local_valid c.toResources (1552 - n) n (by omega)

theorem child_frame (c : Invocation base) (n : Nat) (size : n ≤ 1552) {p : Addr}
    (h : (childArea c.cpu n).Contains p) : (frame c.cpu).Contains p :=
  local_inside c.toResources (1552 - n) n (by omega) h

theorem child_aligned (c : Invocation base) (n : Nat) (size : n ≤ 1552) (mul : n % 8 = 0) :
    (childArea c.cpu n).base.toNat % 8 = 0 := by
  have a := frame_aligned c.toResources
  change ((frame c.cpu).base + BitVec.ofNat 64 (1552-n)).toNat % 8 = 0
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, a,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1552-n < 2^64)]
  omega

theorem child_windows (c : Invocation base) (ctx : Context c.cpu s) (n : Nat)
    (size : n ≤ 1552) (mul : n % 8 = 0) :
    ReadWindow (childArea c.cpu n) s.mem ∧ WriteWindow (childArea c.cpu n) s.mem := by
  constructor <;> intro off aligned inside
  · exact read_region _ _ (child_valid c n size)
      (fun p hit => ctx.read p _ (c.readFrame p (child_frame c n size hit))) _ _
      inside (child_aligned c n size mul) aligned
  · exact write_region _ _ (child_valid c n size)
      (fun p hit => ctx.write p _ (c.writeFrame p (child_frame c n size hit))) _ _
      inside (child_aligned c n size mul) aligned

theorem child_apart (c : Invocation base) (n : Nat) (size : n ≤ 1552) (a : Operand) :
    (childArea c.cpu n).Disjoint (a.region (layout c.cpu)) := by
  intro p hit
  exact a.apart (layout_valid c.toResources) p ⟨child_inside c n size hit.1,hit.2⟩

theorem frame_code (c : Invocation base) (a : Region)
    (inside : ∀ p, a.Contains p → (frame c.cpu).Contains p) (i : Image) :
    a.Disjoint (codeArea c.cpu i) :=
  fun p hit => c.separated p (.inr (inside p hit.1)) (.inr (.inl ⟨i,hit.2⟩))

theorem frame_literal (c : Invocation base) (a : Region)
    (inside : ∀ p, a.Contains p → (frame c.cpu).Contains p) (i : Literal) :
    a.Disjoint (literalArea c.cpu i) :=
  fun p hit => c.separated p (.inr (inside p hit.1)) (.inr (.inr ⟨i,hit.2⟩))

#print axioms operand_window
#print axioms target_window
#print axioms literal_window
#print axioms child_valid
#print axioms child_frame
#print axioms child_aligned
#print axioms child_windows
#print axioms child_apart
#print axioms frame_code
#print axioms frame_literal

end Crypto.BlsSimpleSwu.RISCV64
