import Proofs.BlsKeyValidate.RISCVStatic
import Proofs.BlsKeyValidatePoint.RISCVSerial

set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

namespace Crypto.BlsKeyValidate.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsKeyValidatePoint.RISCV64 (Path CallerMemory callerInput callerOutput parserStatic subgroupStatic
  subgroup_static_independent native_agree_reg code_across_cells)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

structure Arrival (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = pointBase base
  link : t.reg 1#5 = base + 36#64
  stack : t.reg 2#5 = s.reg 2#5 - 256#64
  input : t.reg 10#5 = s.reg 10#5
  scratch : t.reg 11#5 = s.reg 2#5 - 256#64
  destination : t.reg 18#5 = s.reg 11#5

theorem arrival {base : Addr} {s t : CPU} (pc : s.pc = base)
    (agree : BorrowAgreement (scopeAt base s).protected (Crypto.AES128CTR.RISCV64.runDecoded launch s) t) :
    Arrival base s t := by
  have facts := launch_effect pc
  exact ⟨agree.pc.symm.trans facts.pc, (native_agree_reg agree _).trans facts.link,
    (native_agree_reg agree _).trans facts.stack, (native_agree_reg agree _).trans facts.input,
    (native_agree_reg agree _).trans facts.scratch, (native_agree_reg agree _).trans facts.output⟩

theorem child_regions {base : Addr} {s t : CPU} (entered : Arrival base s t) :
    BlsKeyValidatePoint.RISCV64.fullStack t = slice (fullStack s) 0 2768 ∧
    callerInput t = callerInput s ∧ callerOutput t = stage s := by
  refine ⟨?_, by simp only [callerInput, entered.input], ?_⟩
  · simp only [BlsKeyValidatePoint.RISCV64.fullStack, fullStack, slice, entered.stack]
    congr 1
    bv_omega
  · unfold callerOutput stage fullStack slice
    rw [entered.scratch]
    congr 1
    bv_omega

theorem child_exclusive {base : Addr} {s t : CPU} (r : Resources base s) (entered : Arrival base s t)
    (p : Addr) (hit : (BlsKeyValidatePoint.RISCV64.scopeAt (pointBase base) t).exclusive p) :
    (fullStack s).Contains p := by
  obtain ⟨stack, _, out⟩ := child_regions entered
  have valid := stack_valid r
  rcases hit with stk | dst
  · exact slice_inside _ 0 2768 valid (by decide : 0 + 2768 ≤ 3024) (by decide) p (stack ▸ stk)
  · exact slice_inside _ 2768 144 valid (by decide : 2768 + 144 ≤ 3024) (by decide) p (show (stage s).Contains p from out ▸ dst)

theorem child_shared {base : Addr} {s t : CPU} (entered : Arrival base s t)
    (p : Addr) (hit : (BlsKeyValidatePoint.RISCV64.scopeAt (pointBase base) t).shared p) :
    (scopeAt base s).shared p := by
  rcases hit with wrapper | parser | group | input
  · exact .inr (.inl wrapper)
  · exact .inr (.inr (.inl parser))
  · exact .inr (.inr (.inr (.inl ((subgroup_static_independent (pointBase base) t s p).mp group))))
  · exact .inr (.inr (.inr (.inr ((child_regions entered).2.1 ▸ input))))

theorem child_protected {base : Addr} {s t : CPU} (r : Resources base s) (entry : Arrival base s t)
    (p : Addr) (hit : (BlsKeyValidatePoint.RISCV64.scopeAt (pointBase base) t).protected p) :
    (scopeAt base s).protected p :=
  hit.elim (fun h => .inl (child_shared entry p h)) (fun h => .inr (.inl (child_exclusive r entry p h)))

theorem child_input {base : Addr} {s t : CPU} (r : Resources base s) (entry : Arrival base s t)
    (keep : ∀ p, (scopeAt base s).shared p → t.mem.cells p = s.mem.cells p) :
    callerBytes t = callerBytes s := by
  apply Vector.ext
  intro j bound
  have held := caller_region_contains_offset (callerInput s) r.inputValid j bound
  have byte := read8_of_cell _ (keep _ (.inr (.inr (.inr (.inr held)))))
  simp only [callerBytes, Crypto.BlsG1Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn, entry.input]
  exact congrArg UInt8.ofBitVec byte

theorem admit {base : Addr} {s t : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {m n : Machine} {events : List (List Access)}
    (r : Resources base s) (entry : Arrival base s t)
    (path : Path (scopeAt base s) env tick m s events n t) :
    BlsKeyValidatePoint.RISCV64.Resources (pointBase base) t := by
  obtain ⟨stack, input, dst⟩ := child_regions entry
  have valid := stack_valid r
  have stk p (h : (BlsKeyValidatePoint.RISCV64.fullStack t).Contains p) : (fullStack s).Contains p :=
    child_exclusive r entry p (.inl h)
  have out p (h : (callerOutput t).Contains p) : (fullStack s).Contains p :=
    child_exclusive r entry p (.inr h)
  have all p (h : (scopeAt base s).shared p) : t.mem.cells p = s.mem.cells p :=
    path.frame p (.inl h) (fun excl => r.separated p excl h)
  have nsp : (t.reg 2#5).toNat = (s.reg 2#5).toNat - 256 := by
    rw [entry.stack]
    exact BlsFpFromBytes.StandardRISCV64.stack_sub _ (by have := r.room; omega)
  have room := r.room
  have align := r.stackAlign
  have scratch : t.reg 11#5 = t.reg 2#5 := entry.scratch.trans entry.stack.symm
  have pointCells j (inside : j < byteLength BlsKeyValidatePoint.Image.riscvInstructions + 2) :
      t.mem.cells (pointBase base + BitVec.ofNat 64 j) = s.mem.cells (pointBase base + BitVec.ofNat 64 j) :=
    all _ (.inr (.inl (caller_region_contains_offset
      (BlsKeyValidatePoint.RISCV64.wrapperArea (pointBase base)) r.pointPlace.window.noWrap j inside)))
  let fixed : MemorySchedule (fun _ => True) := ⟨fun _ c => c.mem, fun _ _ _ _ => rfl⟩
  have image := code_across_cells (env := fixed) r.point r.pointPlace (fun _ _ => trivial) pointCells
  have geom : t.reg 2#5 = (pointPlacement s).reg 2#5 := by
    rw [entry.stack]
    simp [pointPlacement, Crypto.RISCV64.reg_put]
  have mem : CallerMemory t := by
    refine ⟨by omega, by omega, ?_, ?_, input.symm ▸ r.inputValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [entry.input]
      exact r.inputAlign
    · rw [scratch]
      omega
    · rw [dst]
      exact slice_valid _ 2768 144 valid (by decide : 2768 + 144 ≤ 3024) (by decide)
    · intro p h
      exact r.separated p (.inl (stk p h.1)) (.inr (.inr (.inr (.inr (input ▸ h.2)))))
    · rw [stack, dst]
      exact slices_disjoint _ 0 2768 2768 144 valid (by decide) (by decide : 2768 + 144 ≤ 3024) (by decide) (by decide)
    · intro p h
      exact r.separated p (.inl (out p h.1)) (.inr (.inr (.inr (.inr (input ▸ h.2)))))
    · intro p h
      have hit : (scopeAt base s).shared p := .inr (.inr (.inr (.inr (input ▸ h))))
      exact (path.run.grants p (.inl hit)).2 (r.readInput p (input ▸ h))
    · intro p h
      exact (path.run.grants p (.inr (.inl (stk p h)))).2 (r.readStack p (stk p h))
    · intro p h
      exact (path.run.grants p (.inr (.inl (stk p h)))).1.trans (r.writeStack p (stk p h))
    · intro p h
      exact (path.run.grants p (.inr (.inl (out p h)))).1.trans (r.writeStack p (out p h))
  refine ⟨mem, image.image, ?_, image.place, ?_,
    parser_static r.parser (fun p h => all p (.inr (.inr (.inl h)))),
    subgroup_static r.subgroup geom (fun p h =>
      all p (.inr (.inr (.inr (.inl ((subgroup_static_independent _ _ _ p).mp h)))))),
    fun p e sh => r.separated p (.inl (child_exclusive r entry p e)) (child_shared entry p sh),
    fun p h => r.ram p (child_protected r entry p h), ?_⟩
  · intro j h
    have bound : j < 2 := h
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (pointCells _ (by omega)))).trans (r.pointSuffix j h)
  · have := r.aligned
    change (base + BitVec.ofInt 64 (-176)).toNat % 8 = 0
    bv_omega
  · rw [entry.link]
    have := r.aligned
    bv_omega

end Crypto.BlsKeyValidate.RISCV64
