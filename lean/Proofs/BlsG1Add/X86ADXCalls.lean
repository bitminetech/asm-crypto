import Proofs.BlsG1Add.X86ADXDouble

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.KzgBitReversal.X86_64 (move)

def doubleCall := linkedCall StandardImage.x86ADXDoubleDelta 792
def selectCall := linkedCall StandardImage.x86ADXSelectDelta 806

def installed (base : Val) (target : Int) (site : Nat) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp-8#64) (resume base site)
    rip := base + BitVec.ofInt 64 target}

private theorem call_effect' (base : Val) (target : Int) (site : Nat) (s : Cpu)
    (pc : s.rip = base+BitVec.ofNat 64 site) (live : s.ms = none)
    (safe : canonical (base+BitVec.ofInt 64 target) = true) :
    step (linkedCall target site) s = installed base target site s := by
  have next : s.rip+5#64 = resume base site := by
    rw [pc,resume,BitVec.ofNat_add,BitVec.add_assoc]
  have link : s.rip + 5#64 + BitVec.ofInt 64 (target-site-5) = base+BitVec.ofInt 64 target := by
    rw [next,resume,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add]
    congr 2
    omega
  unfold linkedCall
  rw [step_call_rel _ live (by rwa [link]),installed,link,next]
  rfl

theorem direct_call {base : Val} (c : Invocation base) {s : Cpu} (target : Int) (site : Nat)
    (placed : Placed base s) (live : s.ms = none)
    (pc : s.rip = base+BitVec.ofNat 64 site) (stack : s.regs.get .rsp = (layout c.cpu).work)
    (decoded : instructionAt site = some (linkedCall target site))
    (fits : site+5 ≤ byteLength StandardImage.x86ADXInstructions) (bound : site < 2^64)
    (safe : canonical (base+BitVec.ofInt 64 target) = true) :
    LinkedReplay (family base) c.authority s
      [(s.rip,linkedCall target site,[⟨true,s.regs.get .rsp-8#64,8⟩])] (installed base target site s) := by
  have found := fetch_loaded (placed.images .wrapper) pc bound ((decode_at_eq site).trans decoded)
  have perms : PermittedAccesses c.authority s (linkedCall target site) [⟨true,s.regs.get .rsp-8#64,8⟩] := by
    constructor
    · rintro _ ⟨j,range,rfl⟩
      change j < 5 at range
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
      exact (c.codeRights .wrapper).code _ (by change site+j < byteLength StandardImage.x86ADXInstructions; omega)
    · intro a ha p byte
      obtain rfl := List.mem_singleton.mp ha
      obtain ⟨j,range,rfl⟩ := byte
      change j < 8 at range
      change canonical _ = true ∧ c.authority.writable _
      rw [stack,← call_base]
      exact c.writeStack _ (spill_inside c _ (call_slot_inside c _
        (caller_region_contains_offset _ (call_slot_valid c) j range)))
  rw [← call_effect' base target site s pc live safe]
  exact LinkedReplay.step (family := family base) (r := .wrapper) live found (.call _) rfl perms (.nil _)

theorem double_setup (s : Cpu) (live : s.ms = none) :
    execute doubleArgs s = {s with
      regs := (s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rsp+288#64),
      rip := s.rip+11#64} := by
  have moveSame : move .rdi .rbx = Crypto.Poly1305.X86_64.move .rdi .rbx := rfl
  simp (config := {decide := true}) [doubleArgs, moveSame, address, execute, lea_reg, live,
    Crypto.Poly1305.X86_64.move_effect, Regs.get_set_ne, BitVec.add_assoc]

theorem enter_double {base : Val} (c : Invocation base) {s : Cpu} (ready : AtWrapper c s 781)
    (canonical : ∀ i, inputValue (layout c.cpu) (Crypto.X86_64.byteView s.mem) false i < modulus) :
    let t := execute doubleArgs s
    let entry := installed base StandardImage.x86ADXDoubleDelta 792 t
    ∃ events, LinkedReplay (family base) c.authority s events entry ∧
      DoubleArrival c entry ∧
      entry.regs.get .rbx = s.regs.get .rbx ∧ entry.regs.get .rbp = s.regs.get .rbp ∧
      entry.regs.get .r12 = s.regs.get .r12 ∧
      entry.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base 792) ∧
      events = wrapperEvents doubleArgs s ++ [(t.rip,doubleCall,[⟨true,t.regs.get .rsp-8#64,8⟩])] := by
  let t := execute doubleArgs s
  have code : DataGrants c.authority doubleArgs s := by
    exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have effect := double_setup s ready.ready.live
  have live : t.ms = none := by rw [show t = _ from effect]; exact ready.ready.live
  obtain ⟨seen, plan, _, seenEq⟩ := wrapper_replay scalar_fragments.2.1 ready.ready.pc
    (ready.ready.placed.images .wrapper) (c.codeRights .wrapper) code live
  have pc : t.rip = base+BitVec.ofNat 64 792 := by
    rw [show t = _ from effect, ready.ready.pc, BitVec.add_assoc]
    rfl
  have frame : t.regs.get .rsp = (layout c.cpu).work := by
    rw [show t = _ from effect]
    exact (by simpa [Regs.get_set_ne] using ready.ready.pointers.workspace)
  have call := direct_call c StandardImage.x86ADXDoubleDelta 792 (ready.ready.placed.after plan c.codeRights) live pc frame
    (by decide +kernel) (by decide +kernel) (by decide) c.doubleCanonical
  let entry := installed base StandardImage.x86ADXDoubleDelta 792 t
  have mem : entry.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base 792) := by
    change t.mem.writeSize .q (t.regs.get .rsp-8#64) _ = _
    rw [frame,call_base,show t = _ from effect]
  have combined := plan.append call
  have sameInput (i : Fin 3) :
      inputValue (layout c.cpu) (Crypto.X86_64.byteView entry.mem) false i =
        inputValue (layout c.cpu) (Crypto.X86_64.byteView s.mem) false i := by
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply Crypto.BlsFp2Mul.read_field_agree _ (inputSlot_valid (layout_valid c) false i)
    intro p hit
    exact enter_frame c mem p (fun spill => c.stackSource false p
      ⟨spill_inside c p spill,inputSlot_inside (layout_valid c) false i p hit⟩)
  have ret : entry.mem.readSize .q (entry.regs.get .rsp) = resume base 792 := by
    change (t.mem.writeSize .q (t.regs.get .rsp-8#64) _).readSize .q
      ((t.regs.set .rsp (t.regs.get .rsp-8#64)).get .rsp) = _
    rw [Regs.get_set_same]
    exact readSize_writeSize_q _ _ _
  have registers : entry.regs = (((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rsp+288#64)).set
      .rsp ((layout c.cpu).work-8#64)) := by
    change (t.regs.set .rsp (t.regs.get .rsp-8#64)) = _
    rw [frame,show t = _ from effect]
  refine ⟨_,combined,⟨rfl,live,?_,?_,?_,ready.ready.placed.after combined c.codeRights,
    pool_kept c combined ready.pool,ret,fun i => by rw [sameInput]; exact canonical i⟩,
    ?_,?_,?_,mem,by rw [seenEq]; rfl⟩
  · rw [registers, Regs.get_set_same]
  · rw [registers]
    simp [Regs.get_set_ne, Regs.get_set_same, ready.ready.pointers.workspace]
  · rw [registers]
    simp [Regs.get_set_ne, Regs.get_set_same, ready.ready.pointers.first]
  all_goals rw [registers]; simp [Regs.get_set_ne]

structure SelectArrival {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = Image.selector.address base
  live : s.ms = none
  stack : s.regs.get .rsp = (layout c.cpu).work-8#64
  first : s.regs.get .rdi = (layout c.cpu).first
  second : s.regs.get .rsi = (layout c.cpu).second
  work : s.regs.get .rdx = (layout c.cpu).work
  output : s.regs.get .r12 = (layout c.cpu).destination
  placed : Placed base s
  link : s.mem.readSize .q (s.regs.get .rsp) = resume base 806

theorem select_setup (s : Cpu) (live : s.ms = none) :
    execute selectArgs s = {s with
      regs := ((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rbp)).set
        .rdx (s.regs.get .rsp),
      rip := s.rip+9#64} := by
  have sameMove (r d : GPR) : move r d = Crypto.Poly1305.X86_64.move r d := rfl
  simp (config := {decide := true}) [selectArgs,sameMove,execute,live,
    Crypto.Poly1305.X86_64.move_effect,Regs.get_set_ne,BitVec.add_assoc]

theorem enter_select {base : Val} (c : Invocation base) {entry s : Cpu} (ready : DoubleDone c entry s)
    (first : s.regs.get .rbx = (layout c.cpu).first) (second : s.regs.get .rbp = (layout c.cpu).second)
    (output : s.regs.get .r12 = (layout c.cpu).destination) (placed : Placed base s) :
    let warm := execute selectArgs s
    let t := installed base StandardImage.x86ADXSelectDelta 806 warm
    ∃ events, LinkedReplay (family base) c.authority s events t ∧ SelectArrival c t ∧
      t.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base 806) ∧
      events = wrapperEvents selectArgs s ++ [(warm.rip,selectCall,[⟨true,warm.regs.get .rsp-8#64,8⟩])] := by
  let warm := execute selectArgs s
  have grants : DataGrants c.authority selectArgs s := by
    exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have effect := select_setup s ready.live
  have live : warm.ms = none := by rw [show warm = _ from effect]; exact ready.live
  have nextPC : s.rip = base+BitVec.ofNat 64 797 := ready.pc
  obtain ⟨moves,path,_,traces⟩ := wrapper_replay scalar_fragments.2.2.1 nextPC (placed.images .wrapper)
    (c.codeRights .wrapper) grants live
  have pc : warm.rip = base+BitVec.ofNat 64 806 := by
    rw [show warm = _ from effect,nextPC,BitVec.add_assoc]
    rfl
  have stack : warm.regs.get .rsp = (layout c.cpu).work := by
    rw [show warm = _ from effect]
    simpa [Regs.get_set_ne] using ready.stack
  let t := installed base StandardImage.x86ADXSelectDelta 806 warm
  have call := direct_call c StandardImage.x86ADXSelectDelta 806 (placed.after path c.codeRights) live pc stack
    (by decide +kernel) (by decide +kernel) (by decide) c.selectorCanonical
  have both := path.append call
  have registers : t.regs = ((((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rbp)).set
        .rdx (s.regs.get .rsp)).set .rsp ((layout c.cpu).work-8#64)) := by
    change warm.regs.set .rsp (warm.regs.get .rsp-8#64) = _
    rw [stack,show warm = _ from effect]
  have mem : t.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base 806) := by
    change warm.mem.writeSize .q (warm.regs.get .rsp-8#64) _ = _
    rw [stack,call_base,show warm = _ from effect]
  refine ⟨_,both,⟨rfl,live,?_,?_,?_,?_,?_,placed.after both c.codeRights,?_⟩,mem,by rw [traces]; rfl⟩
  · rw [registers,Regs.get_set_same]
  · rw [registers]
    simp [Regs.get_set_ne,Regs.get_set_same,first]
  · rw [registers]
    simp [Regs.get_set_ne,Regs.get_set_same,second]
  · rw [registers]
    simp [Regs.get_set_ne,Regs.get_set_same,ready.stack]
  · rw [registers]
    simp [Regs.get_set_ne,Regs.get_set_same,output]
  · rw [mem,registers,Regs.get_set_same,call_base]
    exact readSize_writeSize_q _ _ _

end Crypto.BlsG1Add.Standard.X86_64.ADX
