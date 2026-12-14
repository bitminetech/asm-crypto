import Proofs.BlsFp2Sqrt.RISCVGuard

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Baseline (Region)
open Crypto.AES128CTR.RISCV64 (observations observations_length runDecoded run_keeps_register)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFp2Sqrt.ARM64 (written written_frame written_coefficients selectedValue)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFp2Sqrt (mask)

def resultValues (mem : Arm64.Memory) (base : Addr) : Nat × Nat :=
  (readFp2 mem base).values

structure BeforeExit {base : Addr} (c : Invocation base) (s out : CPU) : Prop where
  pc : out.pc = if accepted c.cpu then base+324#64 else base+328#64
  ctx : Context c out
  stack : out.reg 2#5 = (workArea c.cpu).base
  frame : ∀ p, ¬(outputArea c.cpu).Contains p → out.mem.cells p = s.mem.cells p
  failure : accepted c.cpu = false → out.mem = s.mem
  result : ∀ value, reference (inputValue c.cpu) = some value →
    resultValues out.mem (outputArea c.cpu).base = value

private def pairArea (s : CPU) : Region := regionSlice (frame s) 1216 96

private theorem pair_base (s : CPU) : (pairArea s).base = (slot s 2).base := rfl

private theorem pair_next (s : CPU) : (pairArea s).base+48#64 = (slot s 3).base := by
  change (frame s).base+1216#64+48#64 = (frame s).base+1264#64
  rw [BitVec.add_assoc]
  rfl

private theorem pair_window {base : Addr} (c : Invocation base) :
    BlsFpPow.RISCV64.Standard.Window (pairArea c.cpu) := by
  have length : (pairArea c.cpu).Valid := regionSlice_valid _ _ _ (frame_valid c)
    (by change 1216+96 ≤ 1424; decide)
  have stack := slot_window c 2
  have area : (pairArea c.cpu).base = (slot c.cpu 2).base := rfl
  refine ⟨length, area.symm ▸ stack.aligned, ?_⟩
  exact c.stackRAM.offset (k := 1216) (size := 96) (by decide) (by decide)

private theorem root_rights {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (input : s.reg 11 = (pairArea c.cpu).base) (output : s.reg 12 = (outputArea c.cpu).base)
    (ready : accepted c.cpu = true) : RootRights s := by
  have r := pair_window c
  have source : (⟨s.reg 11,96⟩ : Region) = pairArea c.cpu := by rw [input]; rfl
  have target : (⟨s.reg 12,96⟩ : Region) = outputArea c.cpu := by rw [output]; rfl
  have inside (p : Addr) : (pairArea c.cpu).Contains p → (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 1216+96 ≤ 1424; decide) p
  refine ⟨source.symm ▸ r.extent, target.symm ▸ c.output.extent, ?_, ?_, ?_⟩
  · intro p h
    exact c.stackOutput p ⟨inside p (source ▸ h.2), target ▸ h.1⟩
  · intro off a b
    rw [input]
    exact range_read r.extent r.aligned (fun p h => ctx.canRead p (c.readStack p (inside p h))) off a b
  · intro off a b
    rw [output]
    exact range_write c.output.extent c.output.aligned (fun p h => ctx.canWrite p (c.writeOutput ready p h)) off a b

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem store_success {base : Addr} {c : Invocation base} {s t : CPU} (x : RootComputed c s)
    (gate : Guarded c s t) (yes : accepted c.cpu = true) :
    ∃ trace out, Native c t trace out ∧ BeforeExit c s out ∧
      trace = observations outputArgs t ++ rootSchedule (base+298#64) (pairArea c.cpu).base (outputArea c.cpu).base 6 := by
  let p := runDecoded outputArgs t
  let out := rootMany p 6
  let swap := swapRoot c.cpu
  have pcT : t.pc = base+292#64 := gate.pc.trans (if_pos yes)
  have head := output_args_run gate.ctx pcT
  have ready := output_args_state t
  have localCtx := gate.ctx.advance head
  have left : p.reg 11 = (pairArea c.cpu).base := by
    rw [show p.reg 11 = _ from ready.source, gate.registers]
    exact pointer_address x.pointers (.work 2)
  have right : p.reg 12 = (outputArea c.cpu).base := ready.target.trans ((gate.registers 9).trans x.pointers.output)
  have pcP : p.pc = base+298#64 := by
    rw [show p.pc = _ from ready.pc, pcT, BitVec.add_assoc]; rfl
  have tag : p.reg 8 = mask swap :=
    (run_keeps_register _ _ _ (by decide +kernel)).trans ((gate.registers 8).trans x.swap)
  have rights := root_rights localCtx left right yes
  have loop := root_many_linked localCtx swap tag ready.count rights pcP 6 (by decide)
  have values := root_many p swap tag ready.count rights 6 (by decide)
  have latest := localCtx.advance loop
  have load := memory_rights rights swap
  have mem : p.mem = s.mem := ready.mem.trans gate.memory
  have record : resultValues out.mem (outputArea c.cpu).base =
      (if swap then (fromFp (imaginary c.cpu), fromFp (candidate c.cpu))
        else (fromFp (candidate c.cpu), fromFp (imaginary c.cpu))) := by
    have lowEq : (readWords p.mem (p.reg 11)).value = fromFp (candidate c.cpu) := by
      rw [mem,left,pair_base]
      exact x.real
    have highEq : (readWords p.mem (p.reg 11+48#64)).value = fromFp (imaginary c.cpu) := by
      rw [mem,left,pair_next]
      exact x.imag
    have result := written_coefficients load
    simp only [ARM64.destinationArea, output_view_output] at result
    change readFp2 (written (outputView p swap) 6) (p.reg 12) = _ at result
    rw [right] at result
    rw [show out.mem = _ from values.memory, resultValues, result]
    unfold BlsFp2Add.Coefficients.values
    unfold selectedValue ARM64.sourceArea
    simp only [output_view_input, output_view_swap, output_view_mem]
    cases h : swap <;> simp [h]
    · exact ⟨lowEq,highEq⟩
    · exact ⟨highEq,lowEq⟩
  have except : ∀ a, reference (inputValue c.cpu) = some a → resultValues out.mem (outputArea c.cpu).base = a := by
    intro a reference
    have yesTag : normTag c.cpu = 1#64 := by
      have h := yes
      rw [accepted_tag] at h
      exact beq_iff_eq.mp h
    rw [ref_value, if_pos yesTag] at reference
    exact record.trans (Option.some.inj reference)
  have frame : ∀ addr, ¬(outputArea c.cpu).Contains addr → out.mem.cells addr = s.mem.cells addr := by
    intro addr outside
    have frame := written_frame load 6 (by decide) addr
    simp only [ARM64.destinationArea, output_view_output, output_view_mem] at frame
    have relevant : ¬(⟨p.reg 12, 96⟩ : Region).Contains addr := by rw [right]; exact outside
    rw [show out.mem = _ from values.memory]
    exact (frame relevant).trans (congrArg (fun m : Arm64.Memory => m.cells addr) mem)
  have stack : out.reg 2#5 = (workArea c.cpu).base := by
    exact (root_keeps p 6 2 (by decide +kernel)).trans
      ((run_keeps_register _ _ _ (by decide +kernel)).trans ((gate.registers 2).trans x.pointers.work))
  have returned : out.pc = if accepted c.cpu then base+324#64 else base+328#64 := by
    rw [show out.pc = _ from values.pc, if_pos (by decide : (6 : Nat) = 6), if_pos yes, pcP, BitVec.add_assoc]; rfl
  have lead : Native c t _ p := .segment (i := .wrapper) gate.ctx.mapped gate.ctx.scopePermissions wrapper_sail head
  have tail : Native c p _ out := .segment (i := .wrapper) localCtx.mapped localCtx.scopePermissions wrapper_sail loop
  refine ⟨_,out,.append lead tail,⟨returned,latest,stack,frame,?_,except⟩,?_⟩
  · intro no; rw [yes] at no; cases no
  · rw [pcP, left, right]

private theorem store_reject {base : Addr} {c : Invocation base} {s t : CPU} (x : RootComputed c s)
    (gate : Guarded c s t) (no : accepted c.cpu = false) : BeforeExit c s t := by
  refine ⟨?_,gate.ctx,(gate.registers 2).trans x.pointers.work,
    fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) gate.memory, fun _ => gate.memory, ?_⟩
  · rw [gate.pc,if_neg (by simp [no]),if_neg (by simp [no])]
  · intro value hasValue
    have none := no
    rw [accepted,hasValue] at none
    cases none

theorem output_pair {base : Addr} {c d : Invocation base} (pub : SamePublic c d) {s t : CPU}
    (a : RootComputed c s) (b : RootComputed d t) :
    ∃ x y trace, trace.length ≤ 82 ∧ Native c s trace x ∧ Native d t trace y ∧ BeforeExit c s x ∧ BeforeExit d t y := by
  obtain ⟨guard,count,ga,gb,left,right⟩ := guard_pair a b
  cases status : accepted c.cpu
  · have no : accepted d.cpu = false := pub.status.symm.trans status
    exact ⟨_,_,guard,by omega,ga,gb,store_reject a left status,store_reject b right no⟩
  · have yes : accepted d.cpu = true := pub.status.symm.trans status
    obtain ⟨one,x,xa,rx,seq⟩ := store_success a left status
    obtain ⟨two,y,ya,ry,seq'⟩ := store_success b right yes
    have p : (releaseGuard.step s).pc = (releaseGuard.step t).pc :=
      (left.pc.trans (if_pos status)).trans (right.pc.trans (if_pos yes)).symm
    have same : observations outputArgs (releaseGuard.step s) = observations outputArgs (releaseGuard.step t) :=
      sized_phase_public (show sizedPhaseChecked 48 [] [] outputArgs = true by decide +kernel)
        (by decide +kernel) p (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
    have source : (pairArea c.cpu).base = (pairArea d.cpu).base :=
      (pair_base c.cpu).trans ((congrArg Region.base (operand_public pub (.work 2))).trans (pair_base d.cpu).symm)
    rw [seq', ← same, ← source, ← pub.output, ← seq] at ya
    refine ⟨x,y,_,?_,.append ga xa,.append gb ya,rx,ry⟩
    rw [List.length_append,count,seq,List.length_append,observations_length]
    exact Nat.le_refl _

end Crypto.BlsFp2Sqrt.RISCV64
