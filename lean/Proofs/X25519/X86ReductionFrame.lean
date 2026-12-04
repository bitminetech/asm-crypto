import Proofs.X25519.X86FinalLoad

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Ed25519.Freeze.X86_64 (fold addOffset select fold_effect addOffset_effect select_effect
  copy shr63 btr63 adcZero)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem reduction_step (i : Instr) (member : i ∈ reduction) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ (step i s).regs.get .rbp = s.regs.get .rbp := by
  simp only [reduction, fold, addOffset, select, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals
    simp (config := {decide := true}) [copy, shr63, btr63, adcZero, step, Cpu.stopped, live,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.trunc, Value.writeView, Regs.get_set_ne]

private theorem reduction_rbp (code : List Instr) (s : Cpu) (live : s.ms = none)
    (inside : ∀ i ∈ code, i ∈ reduction) : (execute code s).regs.get .rbp = s.regs.get .rbp := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have effect := reduction_step i (inside _ (by simp)) s live
    exact (ih _ effect.1 (fun j hj => inside j (List.mem_cons_of_mem i hj))).trans effect.2

theorem reduction_pc (s : Cpu) (live : s.ms = none) : (execute reduction s).rip = s.rip + 111#64 := by
  let a := execute fold s
  let b := execute fold a
  let c := execute addOffset b
  obtain ⟨_, _, _, _, aliveA, pcA⟩ := fold_effect s live
  obtain ⟨_, _, _, _, aliveB, pcB⟩ := fold_effect a aliveA
  obtain ⟨_, _, _, _, _, aliveC, pcC⟩ := addOffset_effect b aliveB
  obtain ⟨_, _, _, _, _, pcD⟩ := select_effect c aliveC
  simp only [reduction, List.append_assoc, execute_append]
  change (execute select c).rip = _
  rw [pcD, show c.rip = _ from pcC, show b.rip = _ from pcB, show a.rip = _ from pcA]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem reduced_output_frame (s : Cpu) (live : s.ms = none) :
    let out := reducedOutput s
    out.regs.get .rbp = s.regs.get .rbp ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.rip = s.rip + 143#64 ∧
      out.mem = s.mem ∧ out.ms = none := by
  obtain ⟨_, memory, sp, dst, pc, alive⟩ := load_product s live
  obtain ⟨_, awake, sameMem, sameSp⟩ := reduction_effect (execute loadProduct s) alive
  refine ⟨(reduction_rbp reduction _ alive (fun _ h => h)).trans dst, sameSp.trans sp, ?_,
    sameMem.trans memory, awake⟩
  change (execute reduction (execute loadProduct s)).rip = _
  rw [reduction_pc _ alive, pc, BitVec.add_assoc]
  rfl

end Crypto.X25519.Ladder.X86_64
