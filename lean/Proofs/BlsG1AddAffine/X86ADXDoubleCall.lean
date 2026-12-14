import Proofs.BlsG1AddAffine.X86ADXDouble
import Proofs.BlsG1AddAffine.X86ADXReturn

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_write64 byteView_read64 byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.BlsFpNeg (modulus)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFp12Conjugate (slices_disjoint)

def doubleArgs := [move .rdi .rbp, move .rsi .rbx]
def doubleCall := linkedCall x86ADXDoubleDelta 0x285

private theorem double_sites : checkFragment 0x27f doubleArgs = true ∧
    instructionAt 0x285 = some doubleCall ∧ checkFragment 0x28a [jump 0x28a 0x67f] = true := by decide +kernel

theorem prep_effect (s : Cpu) (live : s.ms = none) :
    execute doubleArgs s =
      {s with regs := (s.regs.set .rdi (s.regs.get .rbp)).set .rsi (s.regs.get .rbx), rip := s.rip+6#64} := by
  unfold doubleArgs move
  change step ⟨.mov .q (.reg .rsi) (.reg .rbx),3⟩ (step ⟨.mov .q (.reg .rdi) (.reg .rbp),3⟩ s) = _
  rw [step_mov_reg_reg _ _ _ live]
  rw [step_mov_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [Cpu.getReg,Cpu.setReg,Value.trunc_q,Value.writeView_q,Regs.get_set_ne,
    BitVec.add_assoc]

theorem nonspill_mem_read {base : Val} (c : Invocation base) {before s : Cpu} {off : Nat}
    (mem : s.mem = before.mem.writeSize .q (callSlot c.cpu).base (resume base off))
    (p : Val) (away : ¬(layout c.cpu).spill.Contains p) :
    s.mem.read p = before.mem.read p := by
  exact (byteView_read s.mem p).symm.trans ((read8_of_cell p (enter_frame c mem p away)).trans (byteView_read before.mem p))

theorem enter_double {base : Val} (c : Invocation base) {s : Cpu}
    (ready : AtWrapper c s 0x27f)
    (canonicalInputs : ∀ i, inputValue (layout c.cpu) (byteView s.mem) false i < modulus) :
    ∃ child events, LinkedReplay (family base) c.authority s events child ∧ DoubleArrival c child ∧
      child.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base 0x285) ∧
      events = wrapperEvents doubleArgs s ++
        [((execute doubleArgs s).rip,doubleCall,[⟨true,(execute doubleArgs s).regs.get .rsp-8#64,8⟩])] := by
  let prep := execute doubleArgs s
  let out := step doubleCall prep
  have effect := prep_effect s ready.ready.live
  have live : prep.ms = none := (congrArg Cpu.ms effect).trans ready.ready.live
  obtain ⟨head, replay, _, observed⟩ := wrapper_replay double_sites.1 ready.ready.pc (ready.ready.placed.images .wrapper)
    (c.codeRights .wrapper) (show DataGrants c.authority doubleArgs s from
      ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) live
  have callPC : prep.rip = base+BitVec.ofNat 64 0x285 := by
    rw [show prep.rip = s.rip+6#64 from congrArg Cpu.rip effect,ready.ready.pc,BitVec.add_assoc]
    rfl
  have sp : prep.regs.get .rsp = (layout c.cpu).work := by
    change (execute doubleArgs s).regs.get .rsp = _
    rw [effect]
    simp (config := {decide := true}) [Regs.get_set_ne,ready.ready.pointers.workspace]
  have slot : prep.regs.get .rsp-8#64 = (callSlot c.cpu).base := by rw [sp,call_base]
  have address : prep.rip + 5#64 + BitVec.ofInt 64 (x86ADXDoubleDelta-(↑(0x285 : Nat) : Int)-5) = Image.double.address base := by
    rw [callPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have back : prep.rip+5#64 = resume base 0x285 := by rw [callPC,resume,BitVec.ofNat_add,BitVec.add_assoc]
  have permitted : canonical (prep.rip + 5#64 + BitVec.ofInt 64 (x86ADXDoubleDelta-(↑(0x285 : Nat) : Int)-5)) = true := address ▸ c.doubleCanonical
  have transfer := step_call_rel (BitVec.ofInt 64 (x86ADXDoubleDelta-(↑(0x285 : Nat) : Int)-5)) live permitted
  have result : out = {prep with
      regs := prep.regs.set .rsp (prep.regs.get .rsp-8#64),
      rip := Image.double.address base,
      mem := prep.mem.writeSize .q (prep.regs.get .rsp-8#64) (resume base 0x285)} := by
    unfold out doubleCall linkedCall
    rw [transfer,address,back]
    rfl
  let data : List DataAccess := [⟨true,prep.regs.get .rsp-8#64,8⟩]
  have permission : PermittedAccesses c.authority prep doubleCall data := by
    constructor
    · intro p hit
      obtain ⟨j,fits,rfl⟩ := hit
      rw [callPC,BitVec.add_assoc,← BitVec.ofNat_add]
      change j < 5 at fits
      have width : 0x28a ≤ byteLength x86ADXInstructions := by decide +kernel
      apply (c.codeRights .wrapper).code
      change 645+j < byteLength x86ADXInstructions
      omega
    · intro a hit p inside
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j,fits,rfl⟩ := inside
      change canonical (prep.regs.get .rsp-8#64+BitVec.ofNat 64 j) = true ∧
        c.authority.writable (prep.regs.get .rsp-8#64+BitVec.ofNat 64 j)
      rw [slot]
      exact c.writeStack _ (spill_inside c _ (call_slot_inside c _
        (caller_region_contains_offset _ (call_slot_valid c) _ fits)))
  have fetch := fetch_loaded ((ready.ready.placed.after replay c.codeRights).images .wrapper) callPC
    (by decide : 0x285 < 2^64) ((decode_at_eq _).trans double_sites.2.1)
  have followed : LinkedReplay (family base) c.authority prep [(prep.rip,doubleCall,data)] out :=
    LinkedReplay.step (family := family base) (r := .wrapper) live fetch (.call _) rfl permission (.nil _)
  have run := replay.append followed
  have prepMem : prep.mem = s.mem := by
    change (execute doubleArgs s).mem = _
    rw [effect]
  have memory : out.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base 0x285) := by
    rw [result,slot,prepMem]
  have outReg : out.regs.get .rsi = (layout c.cpu).destination := by
    rw [result,Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rsi)]
    change (execute doubleArgs s).regs.get .rsi = _
    rw [effect]
    simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,ready.ready.pointers.destination]
  have inReg : out.regs.get .rdi = (layout c.cpu).first := by
    rw [result,Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi)]
    change (execute doubleArgs s).regs.get .rdi = _
    rw [effect]
    simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,ready.ready.pointers.first]
  have outSP : out.regs.get .rsp = (layout c.cpu).work-8#64 := by rw [result,Regs.get_set_same,sp]
  have addressLink : out.mem.readSize .q (out.regs.get .rsp) = resume base 0x285 := by
    rw [memory,outSP,← call_base]
    exact readSize_writeSize_q _ _ _
  have const : ∀ i, inputValue (layout c.cpu) (byteView out.mem) false i < modulus := by
    intro i
    have eq := Crypto.BlsFp2Mul.read_field_agree (inputSlot (layout c.cpu) false i).base
      (inputSlot_valid (layout_valid c) false i)
      (fun p hit => enter_frame c memory p (fun seen =>
        c.stackSource false p ⟨spill_inside c p seen,inputSlot_inside (layout_valid c) false i p hit⟩))
    have same := congrArg Crypto.BlsFpNeg.Words.value eq
    have adapted : inputValue (layout c.cpu) (byteView out.mem) false i =
        inputValue (layout c.cpu) (byteView s.mem) false i := same
    rw [adapted]
    exact canonicalInputs i
  have arrivedPC : out.rip = Image.double.address base := by rw [result]
  have arrivedLive : out.ms = none := by rw [result]; exact live
  have arrival : DoubleArrival c out :=
    ⟨arrivedPC,arrivedLive,outSP,outReg,inReg,ready.ready.placed.after run c.codeRights,
      pool_kept c run ready.pool,addressLink,const⟩
  exact ⟨out,_,run,arrival,memory,by rw [observed]⟩

end Crypto.BlsG1AddAffine.X86_64.ADX
