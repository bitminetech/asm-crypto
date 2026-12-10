import Proofs.BlsFpInverse.ARMStandardPublicCore

namespace Crypto.BlsFpInverse.ARM64.Standard

open Crypto.BlsFpInverse.Standard

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (call_observation_public)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ChaCha20.ARM64 (execute)

private theorem entered_run {base : Address} (c : Invocation base) :
    ∃ pre, Replay (imageAt base .inverse) c.cpu enter pre (prepared c.cpu) ∧
      LinkedExecution (imageAt base) c.cpu (pre ++ [instructionObservation powerCall (prepared c.cpu)])
        (poweredEntry c.cpu) := by
  have initial := entry_effect c.cpu (entry_grants c)
  have live : (runDecoded enter c.cpu).status = .Running := by rw [initial]; exact c.active
  obtain ⟨pre, replay, path⟩ := entry_replay c.pc (c.loaded .inverse) (entry_grants c) c.active
  rw [initial] at replay path
  have here : (prepared c.cpu).pc = base + BitVec.ofNat 64 44 := by
    change c.cpu.pc + 44#64 = _
    rw [c.pc]
  have route := wrapper_step (.call _) here (by decide) call_checked
    (path.keeps_code (c.loaded .inverse)) (by rw [← initial]; exact live) (power_entry_running c)
  exact ⟨pre, replay, path.append route⟩

theorem entered_pair {base : Address} {c d : Invocation base} (same : SamePublic c d) :
    ∃ trace, trace.length = 12 ∧
      LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu) ∧
      LinkedExecution (imageAt base) d.cpu trace (poweredEntry d.cpu) := by
  obtain ⟨left, stepS, firstS⟩ := entered_run c
  obtain ⟨right, stepT, firstT⟩ := entered_run d
  have p : (prepared c.cpu).pc = (prepared d.cpu).pc := by
    change c.cpu.pc + 44#64 = d.cpu.pc + 44#64
    rw [c.pc, d.pc]
  have sp : (prepared c.cpu).sp = (prepared d.cpu).sp :=
    congrArg (· - 96#64) same.stack
  have entry := entry_public stepS stepT same
  have call := call_observation_public (BitVec.ofInt 64 (arm64PowDelta - 44)) p sp
  change instructionObservation powerCall (prepared c.cpu) = instructionObservation powerCall (prepared d.cpu) at call
  refine ⟨_, ?_, firstS, ?_⟩
  · rw [List.length_append, stepS.event_count]
    change enter.length + 1 = 12
    decide +kernel
  · rw [entry, call]
    exact firstT

private theorem power_public {base : Address} {c d : Invocation base} {first : List InstructionObservation}
    (same : SamePublic c d)
    (walkS : LinkedExecution (imageAt base) c.cpu first (poweredEntry c.cpu))
    (walkT : LinkedExecution (imageAt base) d.cpu first (poweredEntry d.cpu)) :
    let pc := powerInvocation c walkS
    let qc := powerInvocation d walkT
    Crypto.BlsFpPow.ARM64.Standard.SeedPublic pc qc ∧
    (Crypto.BlsFpPow.ARM64.Standard.exponentArea pc.cpu).base =
      (Crypto.BlsFpPow.ARM64.Standard.exponentArea qc.cpu).base ∧
    (Crypto.BlsFpPow.ARM64.Standard.outputArea pc.cpu).base =
      (Crypto.BlsFpPow.ARM64.Standard.outputArea qc.cpu).base ∧
    pc.exponentWords.value = qc.exponentWords.value ∧
    pc.cpu.readReg64 .lr = qc.cpu.readReg64 .lr := by
  have a := power_entry c.cpu c.pc
  have b := power_entry d.cpu d.pc
  have pc := power_invocation_cpu c walkS
  have qc := power_invocation_cpu d walkT
  have stack (e : Invocation base)
      (walk : LinkedExecution (imageAt base) e.cpu first (poweredEntry e.cpu)) :
      (powerInvocation e walk).cpu.sp = e.cpu.sp - 96#64 :=
    (congrArg State.sp (power_invocation_cpu e walk)).trans
      ((narrow_sp base e.cpu).trans (power_entry e.cpu e.pc).stack)
  refine ⟨⟨(stack c walkS).trans ((congrArg (· - 96#64) same.stack).trans (stack d walkT).symm),
    ?_⟩, ?_, ?_, (argument_value c walkS).trans (argument_value d walkT).symm, ?_⟩
  · have left := (congrArg Crypto.BlsFpPow.ARM64.Standard.inputArea pc).trans (projected_input_area c)
    have right := (congrArg Crypto.BlsFpPow.ARM64.Standard.inputArea qc).trans (projected_input_area d)
    exact (congrArg Crypto.Baseline.Region.base left).trans
      (same.input.trans (congrArg Crypto.Baseline.Region.base right).symm)
  · have left := (congrArg Crypto.BlsFpPow.ARM64.Standard.exponentArea pc).trans (projected_exponent_area c)
    have right := (congrArg Crypto.BlsFpPow.ARM64.Standard.exponentArea qc).trans (projected_exponent_area d)
    exact congrArg Crypto.Baseline.Region.base (left.trans right.symm)
  · have left := (congrArg Crypto.BlsFpPow.ARM64.Standard.outputArea pc).trans (projected_output_area c)
    have right := (congrArg Crypto.BlsFpPow.ARM64.Standard.outputArea qc).trans (projected_output_area d)
    exact (congrArg Crypto.Baseline.Region.base left).trans
      (same.output.trans (congrArg Crypto.Baseline.Region.base right).symm)
  · have left := (congrArg (fun s : State => s.readReg64 .lr) pc).trans (narrow_reg base c.cpu .lr)
    have right := (congrArg (fun s : State => s.readReg64 .lr) qc).trans (narrow_reg base d.cpu .lr)
    exact left.trans (a.link.trans (b.link.symm.trans right.symm))

theorem power_pair {base : Address} {c d : Invocation base} {first : List InstructionObservation}
    (same : SamePublic c d)
    (walkS : LinkedExecution (imageAt base) c.cpu first (poweredEntry c.cpu))
    (walkT : LinkedExecution (imageAt base) d.cpu first (poweredEntry d.cpu)) :
    ∃ outS outT trace, trace.length ≤ 230000 ∧
      LinkedExecution (imageAt base) (poweredEntry c.cpu) trace outS ∧
      LinkedExecution (imageAt base) (poweredEntry d.cpu) trace outT ∧ Powered c outS ∧ Powered d outT := by
  obtain ⟨seed, address, destination, exponent, link⟩ := power_public same walkS walkT
  obtain ⟨u, v, events, count, left, right, afterS, afterT⟩ :=
    Crypto.BlsFpPow.ARM64.Standard.whole_paired _ _ seed address destination exponent link
  obtain ⟨actualS, pathS, valueS⟩ := realize_power c walkS left afterS
  obtain ⟨actualT, pathT, valueT⟩ := realize_power d walkT right afterT
  exact ⟨actualS, actualT, events, count, pathS, pathT, valueS, valueT⟩

end Crypto.BlsFpInverse.ARM64.Standard
