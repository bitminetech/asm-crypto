import Proofs.BlsG1Add.X86ADXStage
import Proofs.BlsG1Add.X86ADXFragments

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.X86_64 (byteView byteView_write64 Event DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)

structure Placed (base : Val) (s : Cpu) : Prop where
  images : ∀ r : Image, loaded r.bytes (r.address base) s

theorem Placed.after {base : Val} {s t : Cpu} {events : List Event} {auth : Authority}
    (placed : Placed base s) (run : LinkedReplay (family base) auth s events t)
    (code : ∀ r : Image, Crypto.X86_64.Linked.CodeAuthority r.bytes (r.address base) auth) : Placed base t :=
  ⟨fun r => run.keeps_code (code r) (placed.images r)⟩

def callSlot (s : Cpu) : Region := slice (stackRegion s) 600 8

theorem call_base (s : Cpu) : (callSlot s).base = (layout s).work-8#64 := by
  change s.regs.get .rsp-1384#64+600#64 = s.regs.get .rsp-776#64-8#64
  bv_omega

theorem call_slot_valid {base : Val} (c : Invocation base) : (callSlot c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change 608 ≤ 1384; decide) (by decide)

theorem call_slot_inside {base : Val} (c : Invocation base) (p : Val) :
    (callSlot c.cpu).Contains p → (layout c.cpu).spill.Contains p := by
  rw [spill_slice]
  have slot : callSlot c.cpu = slice (slice (stackRegion c.cpu) 544 64) 56 8 := by
    simp [callSlot, slice, BitVec.add_assoc]
  rw [slot]
  exact slice_inside _ 56 8
    (slice_valid _ 544 64 c.stackValid (by change 608 ≤ 1384; decide) (by decide))
    (by change 64 ≤ 64; decide) (by decide) p

private theorem address_grants (a : Authority) (s : Cpu) (stage : Stage) :
    DataGrants a (arguments stage) s := by
  rcases stage with ⟨_, _, lhs,rhs⟩
  cases lhs <;> cases rhs <;>
    exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

structure BeforeSite (base : Val) (c : Invocation base) (s : Cpu) (offset : Nat) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 offset
  pointers : Pointers (layout c.cpu) s
  placed : Placed base s
  live : s.ms = none

def nestedEntry (base : Val) (stage : Stage) (off : Nat) (s : Cpu) :=
  entered base stage off (prepared stage s)

theorem enter_call {base : Val} (c : Invocation base) {s : Cpu} (stage : Stage) {start off : Nat}
    (before : BeforeSite base c s start) (site : start + argumentBytes stage = off)
    (args : checkFragment start (arguments stage) = true)
    (decoded : instructionAt off = some (call stage off)) (offsetFits : off+5 ≤ byteLength StandardImage.x86ADXInstructions)
    (fit : off < 2^64) (target : canonical (callee base stage) = true) :
    let child := nestedEntry base stage off s
    ∃ trace, LinkedReplay (family base) c.authority s trace child ∧
      trace.length = (arguments stage).length+1 ∧
      trace = wrapperEvents (arguments stage) s ++
        [((prepared stage s).rip, call stage off, [⟨true,(prepared stage s).regs.get .rsp-8#64,8⟩])] ∧ AtLeaf (layout c.cpu) stage child ∧
      Placed base child ∧ child.ms = none ∧ child.rip = callee base stage ∧
      child.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base off) := by
  let ready := prepared stage s
  let final := nestedEntry base stage off s
  have argInfo := argument_effect stage s before.live
  obtain ⟨moves, replay, length, seen⟩ := wrapper_replay args before.pc (before.placed.images .wrapper)
    (c.codeRights .wrapper) (address_grants c.authority s stage) argInfo.live
  have preparedImage := before.placed.after replay c.codeRights
  have callPC : ready.rip = base + BitVec.ofNat 64 off := by
    change (prepared stage s).rip = _
    rw [argInfo.pc,before.pc,BitVec.add_assoc,← BitVec.ofNat_add,site]
  have rsp : ready.regs.get .rsp-8#64 = (callSlot c.cpu).base := by
    change (prepared stage s).regs.get .rsp-8#64 = _
    rw [argInfo.workspace,before.pointers.workspace,call_base]
  let instruction := call stage off
  let data : List DataAccess := [⟨true,ready.regs.get .rsp-8#64,8⟩]
  have permission : PermittedAccesses c.authority ready instruction data := by
    constructor
    · intro p inside
      obtain ⟨j, range, rfl⟩ := inside
      rw [callPC,BitVec.add_assoc,← BitVec.ofNat_add]
      apply (c.codeRights .wrapper).code
      change off+j < byteLength StandardImage.x86ADXInstructions
      change j < 5 at range
      omega
    · intro a belongs p hit
      obtain rfl := List.mem_singleton.mp belongs
      obtain ⟨j, range, rfl⟩ := hit
      change j < 8 at range
      change canonical _ = true ∧ c.authority.writable _
      rw [rsp]
      exact c.writeStack _ (spill_inside c _ (call_slot_inside c _
        (caller_region_contains_offset _ (call_slot_valid c) j range)))
  have here : decodeAt off = some instruction := (decode_at_eq off).trans decoded
  have fetched := fetch_loaded (preparedImage.images .wrapper) callPC fit here
  have returned := call_effect base stage off ready callPC argInfo.live target
  have followed : LinkedReplay (family base) c.authority ready [(ready.rip,instruction,data)] final := by
    change LinkedReplay (family base) c.authority ready [_] (entered base stage off ready)
    rw [← returned]
    exact LinkedReplay.step (family := family base) (r := .wrapper) argInfo.live fetched
      (.call _) rfl permission (.nil _)
  have path := replay.append followed
  have resolve (o : Operand) : operandAddress s o = (o.region (layout c.cpu)).base := by
    cases o
    · rw [operandAddress,before.pointers.first]; rfl
    · rw [operandAddress,before.pointers.second]; rfl
    · rw [operandAddress,before.pointers.workspace]; rfl
  have regs : AtLeaf (layout c.cpu) stage final := by
    unfold final nestedEntry entered
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same, argInfo.out,argInfo.left,argInfo.right,
        argInfo.firstPointer,argInfo.secondPointer,argInfo.resultPointer,argInfo.workspace,resolve,
        before.pointers.first,before.pointers.second,before.pointers.destination,before.pointers.workspace] <;> rfl
  have memory : final.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base off) := by
    change ready.mem.writeSize .q (ready.regs.get .rsp-8#64) (resume base off) = _
    rw [rsp,show ready.mem = s.mem from argInfo.memory]
  exact ⟨_,path,by simp [length],by rw [seen],regs,before.placed.after path c.codeRights,argInfo.live,rfl,memory⟩

end Crypto.BlsG1Add.Standard.X86_64.ADX
