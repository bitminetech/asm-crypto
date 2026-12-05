import Proofs.KzgFrInverse.X86SetupMemory
import Proofs.KzgFrMul.X86Access

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted push_grants pushInstruction)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses data_grants_append execute_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def inverseSetup := inverseFrame ++ [locateExponent, callPower]

def entersPower (s : Cpu) : Cpu := execute inverseSetup s

theorem empty_step_grant (a : Authority) (s : Cpu) (i : Instr) (h : localAccesses s i = some []) :
    ∃ data, localAccesses s i = some data ∧ ∀ d ∈ data, DataPermitted a d :=
  ⟨[], h, by simp⟩

theorem framed_reg (s : Cpu) (r : GPR) (outside : GPR.rsp ≠ r) :
    (framed s).regs.get r = s.regs.get r := by
  simp only [framed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister,
    Regs.get_set_ne _ _ _ _ outside]

theorem Invocation.stack_grant {base : Val} (c : Invocation base) (write : Bool) (off width : Nat)
    (fit : off + width ≤ 232) :
    DataPermitted c.authority ⟨write, (totalStack c.cpu).base + BitVec.ofNat 64 off, width⟩ := by
  apply region_data c.authority _ c.stack_extent write _ off width fit
  cases write
  · exact c.stackRead
  · exact c.stackWrite

theorem frame_grants {base : Val} (c : Invocation base) (s : Cpu) (start : Nat)
    (fits : start + 48 ≤ 232) (live : s.ms = none)
    (stack : s.regs.get .rsp = (totalStack c.cpu).base + BitVec.ofNat 64 (start + 48))
    (locals : Val) :
    DataGrants c.authority
      ((saveSlots.map pushInstruction) ++ [⟨.bin .sub .q (.reg .rsp) (.imm locals), 4⟩]) s := by
  rw [data_grants_append]
  have atTop : s.regs.get .rsp = ((totalStack c.cpu).base + BitVec.ofNat 64 start) +
      BitVec.ofNat 64 (8 * saveSlots.length) := by
    rw [stack, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  refine ⟨push_grants saveSlots _ s live atTop ?_, ⟨empty_step_grant _ _ _ rfl, trivial⟩⟩
  intro offset inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.stack_grant true (start + offset) 8 (by change offset + 8 ≤ 48 at inside; omega)

theorem Invocation.entry_stack_slots {base : Val} (c : Invocation base) :
    c.cpu.regs.get .rsp = (totalStack c.cpu).base + 232#64 ∧
      (framed c.cpu).regs.get .rsp - 8#64 = (totalStack c.cpu).base + 168#64 := by
  have top : (totalStack c.cpu).base + 232#64 = c.cpu.regs.get .rsp := BitVec.sub_add_cancel ..
  refine ⟨top.symm, ?_⟩
  rw [framed_stack, BitVec.sub_sub, ← top, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxHeartbeats 1000000 in
theorem Invocation.enters_effect {base : Val} (c : Invocation base) :
    entersPower c.cpu = {(framed c.cpu) with
      rip := powerBase base
      regs := ((framed c.cpu).regs.set .rdx (exponentAddress base)).set .rsp ((totalStack c.cpu).base + 168#64)
      mem := (framed c.cpu).mem.writeSize .q ((totalStack c.cpu).base + 168#64) (base + 26#64)} := by
  let f := framed c.cpu
  let u := step locateExponent f
  have loc := locate_effect c.cpu c.live
  have cursor : u.rip = base + 21#64 := (congrArg Cpu.rip loc).trans (congrArg (· + 21#64) c.pc)
  have alive : u.ms = none := (congrArg Cpu.ms loc).trans c.live
  have target : canonical (powerBase base) = true := by
    have allowed := ((c.codeAccess .power).code 0 (by decide +kernel)).1
    simpa only [Wrapper.address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using allowed
  unfold entersPower inverseSetup
  rw [execute_append, frame_effect c.cpu c.live]
  change step callPower u = _
  rw [call_effect u cursor alive target]
  change step locateExponent (framed c.cpu) = _ at loc
  simp (config := {decide := true}) only [u, f, loc, Regs.get_set_ne, c.pc, c.entry_stack_slots.2]

set_option maxHeartbeats 1000000 in
theorem Invocation.inverse_prefix {base : Val} (c : Invocation base) :
    LinkedReplay base c.authority c.cpu (publicEvents inverseSetup c.cpu) (entersPower c.cpu) := by
  have frame : DataGrants c.authority inverseFrame c.cpu :=
    frame_grants c c.cpu 184 (by decide) c.live c.entry_stack_slots.1 8
  have tail : DataGrants c.authority [locateExponent, callPower] (execute inverseFrame c.cpu) := by
    rw [frame_effect c.cpu c.live]
    refine ⟨empty_step_grant _ _ _ rfl, ⟨⟨_, rfl, ?_⟩, trivial⟩⟩
    intro d hit
    have key := List.mem_singleton.mp hit
    subst d
    have loc := locate_effect c.cpu c.live
    change DataPermitted c.authority ⟨true,
      (step locateExponent (framed c.cpu)).regs.get .rsp - 8#64, 8⟩
    rw [loc, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rsp), c.entry_stack_slots.2]
    exact c.stack_grant true 168 8 (by decide)
  have whole : DataGrants c.authority inverseSetup c.cpu :=
    (data_grants_append _ _ _ _).mpr ⟨frame, tail⟩
  have pc : c.cpu.rip = Wrapper.inverse.address base + BitVec.ofNat 64 0 := by
    change c.cpu.rip = base + 0#64
    rw [BitVec.add_zero]
    exact c.pc
  have live : (entersPower c.cpu).ms = none := by rw [c.enters_effect]; exact c.live
  exact fragment_replay inverse_setup_checked pc (c.code .inverse) (c.codeAccess .inverse) whole live

end Crypto.Kzg.FrInverse.X86_64
