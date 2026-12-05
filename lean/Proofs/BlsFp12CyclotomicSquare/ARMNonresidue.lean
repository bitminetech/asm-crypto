import Proofs.BlsFp12CyclotomicSquare.ARMNonresidueBoundary
import Proofs.BlsFp12MulLine.Values
import Proofs.BlsFp2MulNr.ARMEqual

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp12MulLine (twist2_value)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp2MulNr.ARM64
  (prepared subtract_effect add_effect copy_effect serial_abi complete result_words copy_outside
    saved subArgs subEntry sub_registers addArgs addEntry add_registers afterSub afterAdd
    beforeSub beforeAdd afterCopy atCopy field frame frame_base temporary scratch_slice)
open Crypto.HMACSHA256.ARM64 (savedRegister frameMem writeWords_outside)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

private theorem branch_frame (s : Arm64.State) (delta : Word) :
    RegisterFrame saved s (runDecoded [.bl delta] s) := by
  change RegisterFrame saved s (Crypto.ChaCha20.ARM64.execute (.bl delta) s)
  rw [Crypto.Poly1305.ARM64.call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r allowed
  have safe : r ≠ 30#5 := by intro e; subst r; contradiction
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, safe]

set_option maxRecDepth 20000 in
private theorem auxiliary_frame (s : Arm64.State) :
    RegisterFrame (fun n => n == 18) s (complete s) := by
  let keep := fun n : Nat => n == 18
  have restrict (a b : Arm64.State) (f : RegisterFrame saved a b) : RegisterFrame keep a b := by
    refine ⟨?_, f.vectors, f.fpsr, f.threadPointer⟩
    intro r allowed
    have eq : r.toNat = 18 := beq_iff_eq.mp allowed
    apply f.regs
    simp [saved, eq]
  have head : RegisterFrame keep s (subArgs s) :=
    decoded_register_frame _ beforeSub s (by decide +kernel)
  have subJump : RegisterFrame saved (subArgs s) (subEntry s) := branch_frame _ _
  have args : RegisterFrame saved (afterSub s) (addArgs s) :=
    decoded_register_frame _ beforeAdd (afterSub s) (by decide +kernel)
  have addJump : RegisterFrame saved (addArgs s) (addEntry s) := branch_frame _ _
  have tail : RegisterFrame keep (afterAdd s) (complete s) := by
    unfold complete afterCopy atCopy
    rw [← run_append, ← run_append]
    exact decoded_register_frame _ _ _ (by decide +kernel)
  exact (head.trans (restrict _ _ (((subJump.trans (sub_registers _)).trans args).trans
    (addJump.trans (add_registers _))))).trans tail

private theorem saved_index (r : BitVec 5) (bound : 19 ≤ r.toNat ∧ r.toNat ≤ 29) :
    ∃ i : Fin 12, savedRegister i.val = .gpr r := by
  by_cases last : r.toNat = 29
  · have eq : r = 29#5 := BitVec.eq_of_toNat_eq last
    exact ⟨0, by rw [eq]; rfl⟩
  · refine ⟨⟨r.toNat - 17, by omega⟩, ?_⟩
    simp only [savedRegister]
    split <;> try omega
    split <;> try omega
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem nonresidue_frame (s : Arm64.State) (abi : BlsFp2MulNr.ARM64.ABI s) :
    RegisterFrame keepPlatform s (complete s) := by
  have aux := auxiliary_frame s
  refine ⟨?_, aux.vectors, aux.fpsr, aux.threadPointer⟩
  intro r held
  have bounds : 18 ≤ r.toNat ∧ r.toNat ≤ 29 := of_decide_eq_true held
  by_cases first : r.toNat = 18
  · exact aux.regs r (beq_iff_eq.mpr first)
  · obtain ⟨i, eq⟩ := saved_index r ⟨by omega, bounds.2⟩
    rw [← eq]
    exact abi.saved i

attribute [local irreducible] runDecoded

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem nonresidue_execution {base : Word} (c : Invocation base) {s : Arm64.State}
    (d : Destination) (a : Operand) (placed : Loaded base s) (ctx : Context base c.cpu s)
    (go : Located base c.cpu s ⟨d, .nonresidue a⟩)
    (can : (readFp2 s.mem (a.address (layout c.cpu))).canonical) :
    ∃ trace : BlsFp2MulNr.ARM64.Trace,
      BlsFp2MulNr.ARM64.Route (base + BitVec.ofInt 64 arm64NrDelta) s trace ∧
      LinkedExecution base s (trace.events s) (complete s) ∧
      Step (layout c.cpu) ⟨d, .nonresidue a⟩ s.mem (complete s).mem ∧
      (complete s).pc = s.readReg64 .lr ∧ (complete s).status = .Running ∧
      (complete s).sp = s.sp ∧ RegisterFrame keepPlatform s (complete s) := by
  obtain ⟨b, copying, returning, aligned, writes⟩ := nonresidue_access c d a ctx go can
  have pre := prepared s aligned (beq_iff_eq.mp returning.align) writes
  have sub := subtract_effect s b pre
  have add := add_effect s b sub
  have copied := copy_effect s b copying add
  have fin := serial_abi s b returning add copied
  have pc : s.pc = base + BitVec.ofInt 64 arm64NrDelta := go.pc
  have loaded : BlsFp2MulNr.ARM64.Loaded s.pc s := by
    constructor
    intro image
    rw [pc]
    exact placed.images (.nonresidue image)
  obtain ⟨trace, execution⟩ := BlsFp2MulNr.ARM64.run s loaded go.live pre sub add fin
  rw [pc] at execution
  refine ⟨trace, execution, lift_nonresidue execution.path, ⟨?_, ?_⟩,
    fin.returns, fin.running, fin.sp, nonresidue_frame s fin⟩
  · refine ⟨(decode2 (readFp2 s.mem (a.address (layout c.cpu)))).mulByOnePlusI, ?_, ?_⟩
    · cases a <;> rfl
    · have value := result_words s b add copied
      have dest : s.readReg64 .x0 = d.address (layout c.cpu) := go.output
      change (readFp2 (complete s).mem (d.address (layout c.cpu))).values = _
      rw [← dest, fin.memory]
      change (BlsFp2MulNr.ARM64.readCoefficients (afterCopy s).mem (BlsFp2MulNr.ARM64.output s)).values = _
      rw [value]
      have numeric := BlsFp2MulNr.coefficients_reference _ b.canonical
      have source : BlsFp2MulNr.ARM64.input s = a.address (layout c.cpu) := go.first
      rw [source] at numeric ⊢
      exact numeric.trans (twist2_value _ can).symm
  · intro p outsideChild outsideOutput
    have away (hit : (BlsFp2MulNr.ARM64.stack s).Contains p) : False :=
      outsideChild (nonresidue_child c go.stack p hit)
    have temp : ¬(field (BlsFp2MulNr.ARM64.temporary s)).Contains p := fun hit =>
      away (slice_inside _ 0 48 b.stackValid (by change 0+48 ≤ 144; decide) (by decide) _
        ((scratch_slice s).symm ▸ hit))
    have out : ¬(BlsFp2MulNr.ARM64.extension (BlsFp2MulNr.ARM64.output s)).Contains p := by
      change ¬(BlsFp6Neg.fp2Region (s.readReg64 .x0)).Contains p
      rw [go.output]
      exact outsideOutput
    have typed : (frame s).Valid :=
      slice_valid _ 48 96 b.stackValid (by change 48+96 ≤ 144; decide) (by decide)
    have distance := caller_outside_delta _ typed p (fun hit =>
      away (slice_inside _ 48 96 b.stackValid (by change 48+96 ≤ 144; decide) (by decide) _ hit))
    rw [frame_base] at distance
    rw [fin.memory, copy_outside s b add copied p temp out]
    exact writeWords_outside _ _ _ 12 p distance

end Crypto.BlsFp12CyclotomicSquare.ARM64
