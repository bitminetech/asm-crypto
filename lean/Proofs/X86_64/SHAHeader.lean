import Proofs.X86_64.SHAInitialize
import Proofs.X86_64.SHAOperandTrace

namespace Crypto.X86_64.SHA

open X86

private def subtractStack : Instr :=
  ⟨.bin .sub .q (.reg .rsp) (.imm 0x88), 7⟩

private def loadHeader (r : GPR) (disp : Val) : Instr :=
  ⟨.mov .q (.reg r) (.mem {base := some .rdi, disp}), 4⟩

private def resolvePayload : Instr :=
  ⟨.lea .q .rdx {base := some .rdi, index := some .rax}, 4⟩

def entryInstructions : List Instr :=
  [subtractStack, loadHeader .rax 8, loadHeader .rcx 16, resolvePayload]

private theorem decodes :
    decodeAt image 0 = some subtractStack ∧
    decodeAt image 7 = some (loadHeader .rax 8) ∧
    decodeAt image 0xb = some (loadHeader .rcx 16) ∧
    decodeAt image 0xf = some resolvePayload := by decide +kernel

private theorem stack_step (s : Cpu) (live : s.stopped = false) :
    X86.step subtractStack s =
      {s with rip := s.rip + 7, regs := s.regs.set .rsp (s.regs.get .rsp - 0x88), flags := Flags.sub .q (s.regs.get .rsp) 0x88 s.flags} := by
  simp [subtractStack, X86.step, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Flags.subResult]

private theorem header_step (s : Cpu) (r : GPR) (d : Val) (live : s.stopped = false) :
    X86.step (loadHeader r d) s =
      {s with rip := s.rip + 4, regs := s.regs.set r (s.mem.readSize .q (s.regs.get .rdi + d))} := by
  simp [loadHeader, X86.step, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Ea.offset]
  rfl

private theorem payload_step (s : Cpu) (live : s.stopped = false) :
    X86.step resolvePayload s =
      {s with rip := s.rip + 4, regs := s.regs.set .rdx (s.regs.get .rdi + s.regs.get .rax)} := by
  simp [resolvePayload, X86.step, live, Cpu.setReg, Cpu.setRip, Ea.offset, Scale.toVal, Value.writeView]

set_option maxRecDepth 8192 in
/-- The four actual entry instructions reserve stack space, read the original
ByteList offset and length words, and compute the payload pointer. -/
theorem header_loaded (base : Val) (s : Cpu) (code : ImageLoaded base s)
    (live : s.stopped = false) (pc : s.rip = base) :
    ∃ out, LoadedSteps base entryInstructions s out ∧ out.stopped = false ∧
      out.rip = base + 0x13 ∧ out.mem = s.mem ∧ out.xmm = s.xmm ∧
      out.regs = (((s.regs.set .rsp (s.regs.get .rsp - 0x88)).set .rax
        (s.mem.readSize .q (s.regs.get .rdi + 8))).set .rcx
        (s.mem.readSize .q (s.regs.get .rdi + 16))).set .rdx
        (s.regs.get .rdi + s.mem.readSize .q (s.regs.get .rdi + 8)) := by
  let a := {s with rip := s.rip + 7, regs := s.regs.set .rsp (s.regs.get .rsp - 0x88), flags := Flags.sub .q (s.regs.get .rsp) 0x88 s.flags}
  let b := {a with rip := a.rip + 4, regs := a.regs.set .rax (a.mem.readSize .q (a.regs.get .rdi + 8))}
  let c := {b with rip := b.rip + 4, regs := b.regs.set .rcx (b.mem.readSize .q (b.regs.get .rdi + 16))}
  let d := {c with rip := c.rip + 4, regs := c.regs.set .rdx (c.regs.get .rdi + c.regs.get .rax)}
  have aCode : ImageLoaded base a := code
  have bCode : ImageLoaded base b := code
  have cCode : ImageLoaded base c := code
  have fa := loadedOne base s subtractStack 0 code live (by simpa using pc) (by decide) (by decide) decodes.1
  have fb := loadedOne base a (loadHeader .rax 8) 7 aCode (show a.stopped = false from live)
    (by change s.rip + 7 = _; rw [pc]; rfl) (by decide) (by decide) decodes.2.1
  have fc := loadedOne base b (loadHeader .rcx 16) 0xb bCode (show b.stopped = false from live)
    (by change s.rip + 7 + 4 = _; simp [pc, BitVec.add_assoc]) (by decide) (by decide) decodes.2.2.1
  have fd := loadedOne base c resolvePayload 0xf cCode (show c.stopped = false from live)
    (by change s.rip + 7 + 4 + 4 = _; simp [pc, BitVec.add_assoc]) (by decide) (by decide) decodes.2.2.2
  rw [show X86.step subtractStack s = a from stack_step s live] at fa
  rw [show X86.step (loadHeader .rax 8) a = b from header_step a .rax 8 live] at fb
  rw [show X86.step (loadHeader .rcx 16) b = c from header_step b .rcx 16 live] at fc
  rw [show X86.step resolvePayload c = d from payload_step c live] at fd
  refine ⟨d, fa.append (fb.append (fc.append fd)), live, ?_, rfl, rfl, ?_⟩
  · change s.rip + 7 + 4 + 4 + 4 = _
    simp [pc, BitVec.add_assoc]
  · simp [d, c, b, a, Regs.get_set_ne, Regs.get_set_same]

theorem header_data_footprint {base s out events}
    (run : ObservedSteps base entryInstructions s out events) :
    BoundedAccesses (Span (s.regs.get .rdi + 8) 16) (fun _ => False) events := by
  change ObservedSteps base ([subtractStack] ++ [loadHeader .rax 8] ++ [loadHeader .rcx 16] ++ [resolvePayload]) s out events at run
  simp only [List.append_assoc] at run
  obtain ⟨a,sa,more,rfl,step1,more1⟩ := run.splitAt
  obtain ⟨b,sb,more,rfl,step2,more2⟩ := more1.splitAt
  obtain ⟨c,sc,sd,rfl,step3,step4⟩ := more2.splitAt
  have aRDI : a.regs.get .rdi = s.regs.get .rdi := by
    cases step1 with
    | step f t _ terminal =>
      cases terminal
      obtain ⟨live,ran⟩ := ObservedSteps.exec_of_loaded f t
      rw [← ran, stack_step _ live]
      exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)
  have bRDI : b.regs.get .rdi = s.regs.get .rdi := by
    cases step2 with
    | step f t _ terminal =>
      cases terminal
      obtain ⟨live,ran⟩ := ObservedSteps.exec_of_loaded f t
      rw [← ran, header_step _ _ _ live]
      exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdi)).trans aRDI
  refine BoundedAccesses.append (step1.bounded_single (by intro v h; cases h)) ?_
  refine BoundedAccesses.append (step2.bounded_single ?_) ?_
  · intro v h p hp
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨j,hj,rfl⟩ := hp
    exact ⟨j, by change j < 8 at hj; omega, by
      change a.regs.get .rdi + 0#64 + 8#64 + BitVec.ofNat 64 j = _
      rw [BitVec.add_zero, aRDI]
      rfl⟩
  refine BoundedAccesses.append (step3.bounded_single ?_) (step4.bounded_single (by intro v h; cases h))
  intro v h p hp
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨j,hj,rfl⟩ := hp
  refine ⟨8+j, by change j < 8 at hj; omega,?_⟩
  change b.regs.get .rdi + 0#64 + 16#64 + BitVec.ofNat 64 j = _
  rw [BitVec.add_zero, bRDI, BitVec.ofNat_add, ← BitVec.add_assoc]
  rw [BitVec.add_assoc (s.regs.get .rdi) (8 : Val) 8#64]
  rfl

end Crypto.X86_64.SHA
