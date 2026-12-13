import Proofs.BlsPsi2.X86ADXNormalTail
import Proofs.Poly1305.X86BlocksFrameAccess

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots savedBase savedOffset restoredState
  restored_stack_and_link restored_register restored_status restored_live)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_of_events return_observations popData readWord caller_leave_execution)

structure StackWords (original s : Cpu) : Prop where
  link : s.mem.readSize .q (original.regs.get .rsp) = original.mem.readSize .q (original.regs.get .rsp)
  saved : ∀ i : Fin 6, s.mem.readSize .q (savedBase original+BitVec.ofNat 64 (savedOffset i)) =
    original.regs.get (savedReg i)

structure Returned (original s t : Cpu) : Prop where
  pc : t.rip = original.mem.readSize .q (original.regs.get .rsp)
  sp : t.regs.get .rsp = original.regs.get .rsp+8#64
  keep : ∀ i : Fin 6, t.regs.get (savedReg i) = original.regs.get (savedReg i)
  memory : t.mem = s.mem
  status : t.regs.get .rax = s.regs.get .rax
  live : t.ms = none

private theorem exit_base {base : Val} {c : Invocation base} {s : Cpu}
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp-248#64) :
    s.regs.get .rsp+200#64 = savedBase c.cpu := by
  rw [sp,savedBase]
  bv_omega

private theorem return_permissions {base : Val} {c : Invocation base} {s : Cpu}
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp-248#64) (live : s.ms = none) :
    DataGrants c.authority leave s := by
  apply data_grants_of_events (return_observations s 200#64 7 live)
  rw [exit_base sp]
  have eq : ∀ v : Val, popData returnSlots v =
      [0,8,16,24,32,40,48].map (fun off : Nat => readWord (v+BitVec.ofNat 64 off)) := by
    intro v
    simp [popData,returnSlots,BitVec.add_assoc,BitVec.add_zero]
  rw [eq]
  intro e belongs p hit
  obtain ⟨off,member,rfl⟩ := List.mem_map.mp belongs
  obtain ⟨j,jBound,rfl⟩ := hit
  change j < 8 at jBound
  have range : off ≤ 40 ∨ off = 48 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    omega
  rcases range with within | rfl
  · change canonical _ = true ∧ c.authority.readable _
    apply c.readStack
    have atBase : savedBase c.cpu = (frame c.cpu).base+1720#64 := by
      unfold savedBase frame
      change c.cpu.regs.get .rsp-48#64 = c.cpu.regs.get .rsp-1768#64+1720#64
      bv_omega
    change (frame c.cpu).Contains (savedBase c.cpu+BitVec.ofNat 64 off+BitVec.ofNat 64 j)
    rw [atBase,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,
      ← show BitVec.ofNat 64 1720 = 1720#64 from rfl,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (frame_valid c) _ (by change 1720+(off+j) < 1768; omega)
  · change canonical _ = true ∧ c.authority.readable _
    apply c.readIncoming
    change (incoming c.cpu).Contains (c.cpu.regs.get .rsp-48#64+48#64+BitVec.ofNat 64 j)
    rw [BitVec.sub_add_cancel]
    exact caller_region_contains_offset _ c.incomingValid j jBound

set_option maxRecDepth 14000 in
theorem finish {base : Val} {c : Invocation base} {s : Cpu}
    (pc : s.rip = base+400#64)
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp-248#64) (live : s.ms = none)
    (code : loaded x86ShaInstructions base s) (words : StackWords c.cpu s) :
    LinkedReplay (wrapper base) c.authority s (localTrace leave s) (execute leave s) ∧
      Returned c.cpu s (execute leave s) := by
  have top := exit_base sp
  have atLink : s.regs.get .rsp + 200#64 + 48#64 = c.cpu.regs.get .rsp := by
    rw [top,savedBase,BitVec.sub_add_cancel]
  have ran : execute leave s = restoredState s 200#64 7 :=
    caller_leave_execution _ _ _ live (by rw [atLink,words.link]; exact c.returnCanonical)
  have awake : (execute leave s).ms = none := by rw [ran,restored_live]; exact live
  have path := walk_local leave_code leave_straight pc code (c.rights .wrapper) (return_permissions sp live) awake
  obtain ⟨rStack,rLink,rMemory⟩ := restored_stack_and_link s 200#64 7
  refine ⟨path,⟨?_,?_,?_,(congrArg Cpu.mem ran).trans rMemory,?_,awake⟩⟩
  · rw [ran,rLink,atLink]
    exact words.link
  · rw [ran,rStack,sp]
    bv_omega
  · intro i
    rw [ran,restored_register,top]
    exact words.saved i
  · rw [ran,restored_status]

end Crypto.BlsPsi2.X86_64.ADX
