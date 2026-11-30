import Proofs.ChaCha20.X86BlockReplay

namespace Crypto.ChaCha20.X86_64

open X86

def blockPlatform (s : Cpu) := (s.fsBase, s.gsBase, s.mxcsr, s.mmx, s.flags.df, s.xmm.hi)

private def vectorDestination : Op → Option XmmReg
  | .vload _ d _ | .vmovg true _ d _ | .vmovgld _ d _ | .vmov _ d _ | .vbin _ d _ |
    .vshifti _ _ d _ | .vshiftdq _ d _ | .vshuf _ d _ _ => some d
  | _ => none

def savedVector (r : XmmReg) : Bool :=
  !([.x0, .x1, .x2, .x3, .x4, .x5] : List XmmReg).contains r

private def volatileWrites (i : Instr) : Bool :=
  ((vectorDestination i.op).map (fun r => !savedVector r)).getD true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 19000000 in
private theorem vector_writes : blockPath.all volatileWrites = true := by decide +kernel

@[local simp] private theorem xmm_hi_set (x : Xmms) (r : XmmReg) (v : BitVec 128) :
    (x.set r v).hi = x.hi := by cases r <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
set_option linter.unusedSimpArgs false in
private theorem step_context (i : Instr) (s : Cpu) (live : s.ms = none)
    (shape : blockForm i.op = true) (keep : volatileWrites i = true) :
    blockPlatform (step i s) = blockPlatform s ∧
    ∀ r, savedVector r = true → (step i s).getXmm r = s.getXmm r := by
  have noWrite (r : XmmReg) (hr : savedVector r = true) : vectorDestination i.op ≠ some r := by
    intro eq
    simp [volatileWrites, eq, hr] at keep
  rcases i with ⟨op, len⟩
  have form : BlockOp op := ((blockOp op).get shape).down
  cases form
  all_goals
    simp (config := { decide := true }) [step, Cpu.stopped, live, Cpu.setRip, Cpu.setRipChecked, Cpu.halt,
      Cpu.setReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.writeMem128, Cpu.writeMem,
      VBinKind.isMinMax, vbinFlags, Cpu.withSimd, wellFormed2, Operand.isMem, blockPlatform,
      Cpu.setXmm, Cpu.getXmm, Flags.dec]
  all_goals repeat' split
  all_goals try simp only [xmm_hi_set, true_and, and_true]
  all_goals try exact ⟨rfl, fun _ _ => rfl⟩
  all_goals try exact fun _ _ => rfl
  all_goals try exact fun _ _ => trivial
  all_goals
    first
    | rfl
    | intro r hr
      apply Xmms.get_set_ne
      intro eq
      apply noWrite r hr
      simp only [Instr.op, vectorDestination, eq]


theorem BlockReplay.context {base : Val} {authority : Crypto.Baseline.Authority} {s t : Cpu}
    {events : List Crypto.X86_64.Event} (replay : BlockReplay base authority s blockPath events t) :
    blockPlatform t = blockPlatform s ∧ ∀ r, savedVector r = true → t.getXmm r = s.getXmm r := by
  have frame {s t : Cpu} {ops : List Instr} {obs : List Crypto.X86_64.Event}
      (path : BlockReplay base authority s ops obs t) (keep : ops.all volatileWrites = true) :
      blockPlatform t = blockPlatform s ∧ ∀ r, savedVector r = true → t.getXmm r = s.getXmm r := by
    induction path with
    | nil => exact ⟨rfl, fun _ _ => rfl⟩
    | @step s t i tail events accesses live _ form _ _ _ ih =>
      have checked := Bool.and_eq_true_iff.mp keep
      have here := step_context i s live form checked.1
      have later := ih checked.2
      exact ⟨later.1.trans here.1, fun r h => (later.2 r h).trans (here.2 r h)⟩
  exact frame replay vector_writes


set_option maxRecDepth 16384 in
set_option maxHeartbeats 19000000 in
private theorem decoded_vector_writes :
    (blockCode.map (fun code => code.all (fun site => volatileWrites site.2))).getD false = true := by
  decide +kernel

theorem decoded_block_context {s : Cpu} {off : Nat} {i : Instr} (decoded : decodeAt off = some i)
    (live : s.ms = none) (form : blockForm i.op = true) :
    blockPlatform (step i s) = blockPlatform s ∧
    ∀ r, savedVector r = true → (step i s).getXmm r = s.getXmm r := by
  unfold decodeAt Crypto.Keccak256.instructionAt at decoded
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨site, found, result⟩ := Option.bind_eq_some_iff.mp lookup
  have h := decoded_vector_writes
  rw [scanned] at h
  have shape := List.all_eq_true.mp h site (List.mem_of_find?_eq_some found)
  rw [Option.some.inj result] at shape
  exact step_context i s live form shape

end Crypto.ChaCha20.X86_64
