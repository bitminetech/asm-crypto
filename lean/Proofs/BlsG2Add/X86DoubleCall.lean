import Proofs.BlsG2Add.X86DoubleRun

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def doubleArguments : List Instr := [address .rdi (.first 0),address .rsi (.temporary 0)]

def doubleCall : Instr := linkedCall x86DoubleDelta 1255

theorem double_sites : checkFragment 1248 doubleArguments = true ∧ decodeAt 1255 = some doubleCall ∧
    1260 ≤ Crypto.Keccak256.byteLength selectedInstructions := by cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with | mk fast => cases fast <;> decide +kernel

def doubleReady (s : Cpu) : Cpu := execute doubleArguments s

def doubleEntered (base : Val) (s : Cpu) : Cpu :=
  let t := doubleReady s
  { t with regs := t.regs.set .rsp (t.regs.get .rsp-8#64)
           mem := t.mem.writeSize .q (t.regs.get .rsp-8#64) (base+1260#64)
           rip := base+BitVec.ofInt 64 x86DoubleDelta }

theorem double_arguments (s : Cpu) (live : s.ms = none) :
    let t := doubleReady s
    t.regs.get .rsi = s.regs.get .rsp ∧ t.regs.get .rdi = s.regs.get .rbx ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧ t.rip = s.rip+7#64 ∧ t.ms = none := by
  simp (config := {decide := true}) [doubleReady,doubleArguments,address,execute,lea_reg,
    Regs.get_set_same,Regs.get_set_ne,live,BitVec.add_assoc]

theorem enter_double {base : Val} (c : Invocation base) {s : Cpu} (before : AtWrapper c s 1248)
    (canonicalInput : ∀ i, reduced (inputValue (layout c.cpu) (byteView s.mem) false i)) :
    ∃ events, LinkedReplay (family base) c.authority s events (doubleEntered base s) ∧
      events = wrapperEvents doubleArguments s ++
        [((doubleReady s).rip,doubleCall,[⟨true,(doubleReady s).regs.get .rsp-8#64,8⟩])] ∧
      DoubleArrival c (doubleEntered base s) := by
  let t := doubleReady s
  let out := doubleEntered base s
  obtain ⟨outPtr,inPtr,sp,same,atCall,live⟩ := double_arguments s before.ready.live
  have rights : CodeAuthority selectedInstructions base c.authority := by
    simpa only [Image.addr,c.pc] using c.codeRights .wrapper
  have mapped : loaded selectedInstructions base s := by
    simpa only [Image.addr,c.pc] using before.ready.placed.images .wrapper
  have argumentsGranted : Crypto.P256.ModAdd.X86_64.DataGrants c.authority doubleArguments s := by
    refine ⟨⟨[],rfl,?_⟩,⟨⟨[],rfl,?_⟩,trivial⟩⟩ <;> simp
  obtain ⟨events,prepared,_,seen⟩ := wrapper_replay double_sites.1 before.ready.pc mapped rights argumentsGranted live
  have stack : t.regs.get .rsp-8#64 = (callSlot c.cpu).base := by
    rw [show t.regs.get .rsp = s.regs.get .rsp from sp,before.ready.pointers.workspace,call_base]
  have pc : t.rip = base+1255#64 := by
    rw [show t.rip = s.rip+7#64 from atCall,before.ready.pc,BitVec.add_assoc]
    rfl
  let data : List DataAccess := [⟨true,t.regs.get .rsp-8#64,8⟩]
  have grants : PermittedAccesses c.authority t doubleCall data := by
    constructor
    · intro p hit
      obtain ⟨j,h,rfl⟩ := hit
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
      apply rights.code
      have enough := double_sites.2.2
      change j < 5 at h
      change 1255+j < Crypto.Keccak256.byteLength selectedInstructions
      omega
    · intro access member p hit
      obtain rfl := List.mem_singleton.mp member
      obtain ⟨j,h,rfl⟩ := hit
      change j < 8 at h
      change canonical _ = true ∧ c.authority.writable _
      rw [stack]
      exact c.writeStack _ (spill_inside c _ (call_slot_inside c _
        (caller_region_contains_offset _ (call_slot_valid c) j h)))
  have target : t.rip+5#64+BitVec.ofInt 64 (x86DoubleDelta - 1255 - 5) =
      base+BitVec.ofInt 64 x86DoubleDelta := by
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have returnPC : t.rip+5#64 = base+1260#64 := by rw [pc,BitVec.add_assoc]; rfl
  have arrived : step doubleCall t = out := by
    rw [doubleCall,linkedCall,step_call_rel _ live
      (target.symm ▸ c.doubleCanonical)]
    have exactTarget : (doubleReady s).rip+5#64+BitVec.ofInt 64
        (x86DoubleDelta - ((1255 : Nat) : Int) - 5) = base+BitVec.ofInt 64 x86DoubleDelta := target
    have exactReturn : (doubleReady s).rip+5#64 = base+1260#64 := returnPC
    rw [exactTarget,exactReturn]
    rfl
  have fetch := fetch_loaded (prepared.keeps_code rights mapped) pc (by decide : 1255 < 2^64) double_sites.2.1
  have call : LinkedReplay (family base) c.authority t [(t.rip,doubleCall,data)] out := by
    rw [← arrived]
    exact .step (r := ()) live fetch (.shared (.call _)) rfl grants (.nil _)
  have run := prepared.append call
  have placed := before.ready.placed.after (by rw [c.pc]; exact run) c.codeRights
  have mem : out.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base 1255) := by
    change t.mem.writeSize .q (t.regs.get .rsp-8#64) (base+1260#64) = _
    rw [stack,show t.mem = s.mem from same]
    rfl
  have context := before.pool.frame c (fun op p hit => call_outside c mem p
    (fun spill => c.stackArithmetic op p ⟨spill_inside c p spill,hit⟩))
  refine ⟨_,run,by rw [seen],⟨rfl,live,?_,?_,?_,placed,context,?_,?_⟩⟩
  · change (t.regs.set .rsp (t.regs.get .rsp-8#64)).get .rsp = _
    rw [Regs.get_set_same,sp,before.ready.pointers.workspace]
  · change (t.regs.set .rsp (t.regs.get .rsp-8#64)).get .rsi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide),show t.regs.get .rsi = _ from outPtr,before.ready.pointers.workspace]
  · change (t.regs.set .rsp (t.regs.get .rsp-8#64)).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide),show t.regs.get .rdi = _ from inPtr,before.ready.pointers.first]
  · change out.mem.readSize .q ((t.regs.set .rsp (t.regs.get .rsp-8#64)).get .rsp) = _
    rw [Regs.get_set_same,stack,mem,Crypto.X86_64.read64_write64]
    rfl
  · intro i
    change reduced (operandValue (layout c.cpu) (byteView out.mem) (.first i))
    rw [call_operand c mem (.first i)]
    exact canonicalInput i

end Crypto.BlsG2Add.X86_64
