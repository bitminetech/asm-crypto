import Proofs.BlsFpSqrt.RISCVFragments

namespace Crypto.BlsFpSqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (Replay loaded CodeGrants DataGrants execute dataGrants_append)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots loadOne returnCode)

private def reload (slot : FrameSlot) := wrapped (loadOne .hkdfExpand slot)

private theorem reload_effect (s : CPU) (slot : FrameSlot) :
    (reload slot).step s = (s.advance 2).put slot.register
      (s.mem.read64 (slot.address .hkdfExpand s)) := rfl

private theorem reload_grants (s : CPU) (lanes : List FrameSlot)
    (stable : ∀ slot ∈ lanes, slot.register ≠ 2#5)
    (canRead : ∀ slot ∈ lanes, (Access.read (slot.address .hkdfExpand s) .double).permitted s.mem = true) :
    DataGrants (lanes.map reload) s := by
  induction lanes generalizing s with
  | nil => trivial
  | cons slot tail ih =>
    let next := (reload slot).step s
    have memory : next.mem = s.mem := by
      change ((reload slot).step s).mem = s.mem
      rw [reload_effect s slot]
      rfl
    have sp : next.reg 2#5 = s.reg 2#5 := by
      change ((reload slot).step s).reg 2#5 = s.reg 2#5
      rw [reload_effect s slot]
      simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
      exact if_neg (Ne.symm (stable slot List.mem_cons_self))
    have remainder : DataGrants (tail.map reload) next := by
      apply ih next (fun lane inside => stable lane (List.mem_cons_of_mem _ inside))
      intro lane inside
      rw [memory, FrameSlot.address, sp, ← FrameSlot.address]
      exact canRead lane (List.mem_cons_of_mem _ inside)
    refine ⟨?_, remainder⟩
    change ((Access.read (slot.address .hkdfExpand s) .double).permitted s.mem && true) = true
    rw [Bool.and_true]
    exact canRead slot List.mem_cons_self

theorem finish_grants (s : CPU) (n : Addr)
    (canRead : ∀ slot ∈ frameSlots, (Access.read (slot.address .hkdfExpand s) .double).permitted s.mem = true) :
    DataGrants (finish n) s := by
  have split : finish n = [setStatus n] ++ (frameSlots.map reload ++
      [wrapped (.scalar ⟨.addi 2#5 2#5 208#64, 2⟩), wrapped (.scalar ⟨.ret, 2⟩)]) := by
    simp only [finish, returnCode, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.map_map]
    rfl
  have stable : ∀ slot ∈ frameSlots, slot.register ≠ 2#5 := by decide +kernel
  have unchanged : (reported s n).reg 2#5 = s.reg 2#5 := by
    simp only [reported, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    exact if_neg (by decide)
  have readable : ∀ slot ∈ frameSlots,
      (Access.read (slot.address .hkdfExpand (reported s n)) .double).permitted (reported s n).mem = true := by
    intro slot has
    change (Access.read (slot.address .hkdfExpand (reported s n)) .double).permitted s.mem = true
    rw [FrameSlot.address, unchanged, ← FrameSlot.address]
    exact canRead slot has
  rw [split, dataGrants_append]
  change DataGrants [setStatus n] s ∧ DataGrants _ ((setStatus n).step s)
  rw [report, dataGrants_append]
  exact ⟨⟨rfl, trivial⟩, reload_grants _ _ stable readable, ⟨rfl, rfl, trivial⟩⟩

end Crypto.BlsFpSqrt.RISCV64
