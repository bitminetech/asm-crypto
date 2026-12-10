import Proofs.BlsG1Uncompress.RISCVFiniteReplay
import Proofs.BlsFpNeg.RISCV64StandardArithmetic

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop runCopy)

def negCopySetup : List Op :=
  [insn (.addi 29 2 48) 4, insn (.addi 30 2 144) 4, insn (.addi 7 0 6) 2]

set_option maxRecDepth 15000 in
theorem neg_copy_setup_effect (s : CPU) :
    let t := execute negCopySetup s
    t.reg 29#5 = s.reg 2#5 + 48#64 ∧ t.reg 30#5 = s.reg 2#5 + 144#64 ∧
    t.reg 7#5 = 6#64 ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [negCopySetup, execute, insn,
    Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_advance]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem neg_copy_setup_checked : checkFragment 0x14a negCopySetup = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem neg_copy_loop_checked : checkFragment 0x154 copyLoop = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem neg_copy_loop_paired {base : Addr} (s t : CPU)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 29#5, 30#5, 7#5] s t)
    (posS : ∀ n < 6, (runCopy s n).pc = base + 0x154#64)
    (posT : ∀ n < 6, (runCopy t n).pc = base + 0x154#64)
    (dataS : ∀ n < 6, DataGrants copyLoop (runCopy s n))
    (dataT : ∀ n < 6, DataGrants copyLoop (runCopy t n))
    (n : Nat) (fits : n ≤ 6) :
    Replay base s (copyEvents s n) (runCopy s n) ∧
      Replay base t (copyEvents s n) (runCopy t n) ∧
      PublicFlow [0#5, 29#5, 30#5, 7#5] (runCopy s n) (runCopy t n) := by
  induction n with
  | zero => exact ⟨.nil _, .nil _, same⟩
  | succ n ih =>
    have before : n ≤ 6 := by omega
    have count : n < 6 := by omega
    obtain ⟨frontS, frontT, flow⟩ := ih before
    obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
    obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
    have stepS := fragment_replay neg_copy_loop_checked (posS n count) is es (dataS n count)
    have stepT := fragment_replay neg_copy_loop_checked (posT n count) it et (dataT n count)
    have visible := public_fragment (ops := copyLoop) (selected := [0#5, 29#5, 30#5, 7#5])
      (by decide +kernel) flow
    rw [← visible.1] at stepT
    exact ⟨frontS.append stepS, frontT.append stepT, visible.2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem neg_copy_copy_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x14a#64) (pcT : t.pc = base + 0x14a#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5] s t)
    (posS : ∀ n < 6, (runCopy (execute negCopySetup s) n).pc = base + 0x154#64)
    (posT : ∀ n < 6, (runCopy (execute negCopySetup t) n).pc = base + 0x154#64)
    (dataS : ∀ n < 6, DataGrants copyLoop (runCopy (execute negCopySetup s) n))
    (dataT : ∀ n < 6, DataGrants copyLoop (runCopy (execute negCopySetup t) n)) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (runCopy (execute negCopySetup s) 6) ∧
      Replay base t events (runCopy (execute negCopySetup t) 6) := by
  have firstS := fragment_replay neg_copy_setup_checked pcS imageS entryS (DataGrants.no_memory negCopySetup s (by decide +kernel))
  have firstT := fragment_replay neg_copy_setup_checked pcT imageT entryT (DataGrants.no_memory negCopySetup t (by decide +kernel))
  have flow := public_fragment (ops := negCopySetup) (selected := [0#5, 29#5, 30#5, 7#5]) (by decide +kernel) same
  rw [← flow.1] at firstT
  obtain ⟨is, es⟩ := firstS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := firstT.keeps_code imageT entryT
  obtain ⟨loopS, loopT, _⟩ := neg_copy_loop_paired _ _ is it es et flow.2 posS posT dataS dataT 6 (by decide)
  exact ⟨observations negCopySetup s ++ copyEvents (execute negCopySetup s) 6, (by simp only [copyEvents, List.length_append, List.length_nil, Crypto.AES128CTR.RISCV64.observations_length]; decide), firstS.append loopS, firstT.append loopT⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem neg_copy_copy_positions (base : Addr) (s : CPU) (pc : s.pc = base + 0x14a#64)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 48#64) 6).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 48#64) 6)) :
    (∀ n < 6, (runCopy (execute negCopySetup s) n).pc = base + 0x154#64) ∧
      (runCopy (execute negCopySetup s) 6).pc = base + 0x166#64 ∧
      (runCopy (execute negCopySetup s) 6).reg 2#5 = s.reg 2#5 := by
  let ready := execute negCopySetup s
  obtain ⟨src, dst, count, stack, mem⟩ := neg_copy_setup_effect s
  change ready.reg 29#5 = _ at src
  change ready.reg 30#5 = _ at dst
  change ready.reg 7#5 = _ at count
  change ready.reg 2#5 = _ at stack
  have destination : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 6).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 6).Valid
    rw [dst]; exact destValid
  have source : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 6).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 6).Valid
    rw [src]; exact sourceValid
  have apart : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 6) := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 6)
    rw [dst, src]; exact separate
  have readyPC : ready.pc = base + 0x154#64 := by
    have advance := Crypto.AES128CTR.RISCV64.linear_run_pc negCopySetup s (by decide +kernel)
    simp (config := {decide := true}) [negCopySetup, insn, Crypto.BlsFp6Mul.RISCV64.move,
      Crypto.AES128CTR.RISCV64.Op.width, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.width,
      Crypto.HMACSHA256.RISCV64.Op.width, pc, BitVec.add_assoc] at advance ⊢
    exact advance
  constructor
  · intro n bound
    have effect := Crypto.BlsFp2Mul.RISCV64.copy_six ready count destination source (Or.inr apart) n (by omega)
    rw [effect.pc, if_neg (by omega : n ≠ 6)]
    exact readyPC
  · have effect := Crypto.BlsFp2Mul.RISCV64.copy_six ready count destination source (Or.inr apart) 6 (by decide)
    refine ⟨?_, effect.stack.trans stack⟩
    rw [effect.pc, if_pos rfl, readyPC, BitVec.add_assoc]
    rfl

set_option maxRecDepth 20000 in
theorem neg_copy_loop_grants (s : CPU)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 48#64) 6).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 48#64) 6))
    (readable : ∀ n < 6, (Crypto.RISCV64.Access.read
      (s.reg 2#5 + 48#64 + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true)
    (writable : ∀ n < 6, (Crypto.RISCV64.Access.write
      (s.reg 2#5 + 144#64 + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true) :
    ∀ n < 6, DataGrants copyLoop (runCopy (execute negCopySetup s) n) := by
  intro n bound
  let ready := execute negCopySetup s
  obtain ⟨src0, dst0, count, stack, memory⟩ := neg_copy_setup_effect s
  change ready.reg 29#5 = _ at src0
  change ready.reg 30#5 = _ at dst0
  change ready.reg 7#5 = _ at count
  change ready.mem = _ at memory
  have destination : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 6).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 6).Valid
    rw [dst0]; exact destValid
  have source : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 6).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 6).Valid
    rw [src0]; exact sourceValid
  have apart : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 6) := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 6)
    rw [dst0, src0]; exact separate
  have effect := Crypto.BlsFp2Mul.RISCV64.copy_six ready count destination source (Or.inr apart) n (by omega)
  have src : (runCopy ready n).reg 29#5 = s.reg 2#5 + 48#64 + BitVec.ofNat 64 (8 * n) := by
    change Crypto.BlsFp12Conjugate.RISCV64.source (runCopy ready n) = _
    rw [effect.src]
    change ready.reg 29#5 + _ = _
    rw [src0]
  have dst : (runCopy ready n).reg 30#5 = s.reg 2#5 + 144#64 + BitVec.ofNat 64 (8 * n) := by
    change Crypto.BlsFp12Conjugate.RISCV64.target (runCopy ready n) = _
    rw [effect.dst]
    change ready.reg 30#5 + _ = _
    rw [dst0]
  apply one_loop_data
  · rw [src]
    apply copy_keeps_permitted
    rw [memory]
    exact readable n bound
  · rw [dst]
    apply copy_keeps_permitted
    rw [memory]
    exact writable n bound



set_option maxHeartbeats 3000000 in
theorem neg_copied_root (s : CPU)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion ((s.reg 2#5 + 48#64)) 6).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion ((s.reg 2#5 + 48#64)) 6)) :
    let t := execute negCopySetup s
    (Crypto.BlsFp12Conjugate.RISCV64.runCopy t 6).mem =
      Crypto.BlsFp12Conjugate.copyWords s.mem (s.reg 2#5 + 144#64) ((s.reg 2#5 + 48#64)) 6 ∧
    (Crypto.BlsFp12Conjugate.RISCV64.runCopy t 6).reg 2#5 = s.reg 2#5 := by
  let t := execute negCopySetup s
  obtain ⟨src, dst, count, stack, mem⟩ := neg_copy_setup_effect s
  change t.reg 29#5 = (s.reg 2#5 + 48#64) at src
  change t.reg 30#5 = s.reg 2#5 + 144#64 at dst
  change t.reg 7#5 = 6#64 at count
  change t.mem = s.mem at mem
  change t.reg 2#5 = s.reg 2#5 at stack
  have facts := Crypto.BlsFp2Mul.RISCV64.copy_six t count (by simpa [Crypto.BlsFp12Conjugate.RISCV64.target, dst] using destValid)
    (by simpa [Crypto.BlsFp12Conjugate.RISCV64.source, src] using sourceValid)
    (Or.inr (by simpa [Crypto.BlsFp12Conjugate.RISCV64.target, Crypto.BlsFp12Conjugate.RISCV64.source, dst, src] using separate)) 6 (by decide)
  refine ⟨?_, facts.stack.trans stack⟩
  simpa [Crypto.BlsFp12Conjugate.RISCV64.target, Crypto.BlsFp12Conjugate.RISCV64.source, dst, src, mem] using facts.memory


theorem neg_copied_root_words (s : CPU)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 48#64) 6).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 48#64) 6)) :
    Crypto.BlsFpNeg.RISCV64.Standard.memoryWords (runCopy (execute negCopySetup s) 6) (s.reg 2#5 + 144#64) =
      Crypto.BlsFpNeg.RISCV64.Standard.memoryWords s (s.reg 2#5 + 48#64) := by
  have mem := (neg_copied_root s sourceValid destValid separate).1
  change Crypto.BlsFpNeg.ARM64.readWords (runCopy (execute negCopySetup s) 6).mem (s.reg 2#5 + 144#64) =
    Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 2#5 + 48#64)
  rw [mem]
  exact Crypto.BlsG1Uncompress.ARM64.copied_field _ _ _


theorem neg_copy_saved (s : CPU) (r : Crypto.RISCV64.Reg)
    (setup : ∀ op ∈ negCopySetup, op.registerTarget ≠ some r)
    (loop : ∀ op ∈ copyLoop, op.registerTarget ≠ some r) (n : Nat) :
    (runCopy (execute negCopySetup s) n).reg r = s.reg r := by
  have setupSaved : (execute negCopySetup s).reg r = s.reg r := by
    exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ setup
  have loopSaved (q : CPU) : (execute copyLoop q).reg r = q.reg r := by
    exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ loop
  induction n with
  | zero => exact setupSaved
  | succ n ih =>
    change (execute copyLoop (runCopy (execute negCopySetup s) n)).reg r = s.reg r
    exact (loopSaved _).trans ih

theorem neg_copy_saved_output (s : CPU) : (runCopy (execute negCopySetup s) 6).reg 18#5 = s.reg 18#5 :=
  neg_copy_saved s 18#5 (by decide +kernel) (by decide +kernel) 6

end Crypto.BlsG1Uncompress.RISCV64
