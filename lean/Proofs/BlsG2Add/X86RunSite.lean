import Proofs.BlsG2Add.X86Resources
import Proofs.BlsG2Add.X86Fragments

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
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

structure Placed (initial s : Cpu) : Prop where
  images : ∀ r : Image, loaded r.bytes (r.addr initial) s

theorem Placed.after {initial s t : Cpu} {events : List Event} {auth : Authority}
    (placed : Placed initial s) (run : LinkedReplay (family initial.rip) auth s events t)
    (code : ∀ r : Image, Crypto.X86_64.Linked.CodeAuthority r.bytes (r.addr initial) auth) : Placed initial t :=
  ⟨fun r => run.keeps_code (code r) (placed.images r)⟩

structure AtLeaf (l : Layout) (stage : Stage) (s : Cpu) : Prop where
  output : s.regs.get (if stage.callee = .square then .rsi else .rdx) = (workSlot l stage.output).base
  left : s.regs.get .rdi = (operandRegion l stage.left).base
  right : stage.callee ≠ .square → s.regs.get .rsi = (operandRegion l stage.right).base
  first : s.regs.get .rbx = l.first
  second : s.regs.get .rbp = l.second
  destination : s.regs.get .r12 = l.destination
  stack : s.regs.get .rsp = l.work - 8#64

def callSlot (s : Cpu) : Region := slice (stackRegion s) 1336 8

theorem call_base (s : Cpu) : (callSlot s).base = (layout s).work-8#64 := by
  change s.regs.get .rsp - 2456#64 + 1336#64 = s.regs.get .rsp - 1112#64 - 8#64
  bv_omega

theorem call_slot_valid {base : Val} (c : Invocation base) : (callSlot c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change 1344 ≤ 2456; decide) (by decide)

theorem call_slot_inside {base : Val} (c : Invocation base) (p : Val) :
    (callSlot c.cpu).Contains p → (layout c.cpu).spill.Contains p := by
  rw [spill_slice]
  have slot : callSlot c.cpu = slice (slice (stackRegion c.cpu) 1016 328) 320 8 := by
    simp [callSlot, slice, BitVec.add_assoc]
  rw [slot]
  exact slice_inside _ 320 8
    (slice_valid _ 1016 328 c.stackValid (by change 1344 ≤ 2456; decide) (by decide))
    (by change 328 ≤ 328; decide) (by decide) p

private theorem address_grants (a : Authority) (s : Cpu) (stage : Stage) :
    DataGrants a (arguments stage) s := by
  rcases stage with ⟨op, i, lhs, rhs⟩
  by_cases unary : (Stage.mk op i lhs rhs).callee = .square
  · have eq : arguments ⟨op, i, lhs, rhs⟩ = [address .rdi lhs, address .rsi (.temporary i)] := by
      simp [arguments, unary]
    rw [eq]
    cases lhs <;> exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · have eq : arguments ⟨op, i, lhs, rhs⟩ = [address .rdi lhs, address .rsi rhs, address .rdx (.temporary i)] := by
      simp [arguments, unary]
    rw [eq]
    cases lhs <;> cases rhs <;> exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

structure BeforeSite (base : Val) (c : Invocation base) (s : Cpu) (offset : Nat) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 offset
  pointers : Pointers (layout c.cpu) s
  placed : Placed c.cpu s
  live : s.ms = none

def nestedEntry (base : Val) (stage : Stage) (off : Nat) (s : Cpu) :=
  entered base stage off (prepared stage s)

theorem enter_call {base : Val} (c : Invocation base) {s : Cpu} (stage : Stage) {start off : Nat}
    (before : BeforeSite base c s start) (site : start + argumentBytes stage = off)
    (args : checkFragment start (arguments stage) = true)
    (decoded : decodeAt off = some (linkedCall (delta stage.callee) off)) (offsetFits : off+5 ≤ byteLength selectedInstructions)
    (fit : off < 2^64) (target : canonical (calleeAddress base stage) = true) :
    let child := nestedEntry base stage off s
    ∃ trace, LinkedReplay (family base) c.authority s trace child ∧
      trace.length = (arguments stage).length+1 ∧
      trace = wrapperEvents (arguments stage) s ++
        [((prepared stage s).rip, linkedCall (delta stage.callee) off, [⟨true,(prepared stage s).regs.get .rsp-8#64,8⟩])] ∧ AtLeaf (layout c.cpu) stage child ∧
      Placed c.cpu child ∧ child.ms = none ∧ child.rip = calleeAddress base stage ∧
      child.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base off) := by
  let ready := prepared stage s
  let final := nestedEntry base stage off s
  have rights : Crypto.X86_64.Linked.CodeAuthority selectedInstructions base c.authority := by
    simpa only [Image.addr, c.pc] using c.codeRights .wrapper
  have mapped : loaded selectedInstructions base s := by
    simpa only [Image.addr, c.pc] using before.placed.images .wrapper
  have persist {q t : Cpu} {e : List Event} (before : Placed c.cpu q)
      (path : LinkedReplay (family base) c.authority q e t) : Placed c.cpu t :=
    before.after (by rw [c.pc]; exact path) c.codeRights
  have argInfo := argument_effect stage s before.live
  obtain ⟨moves, replay, length, seen⟩ := wrapper_replay args before.pc mapped rights (address_grants c.authority s stage) argInfo.live
  have preparedImage := persist before.placed replay
  have callPC : ready.rip = base + BitVec.ofNat 64 off := by
    change (prepared stage s).rip = _
    rw [argInfo.pc,before.pc,BitVec.add_assoc,← BitVec.ofNat_add,site]
  have rsp : ready.regs.get .rsp-8#64 = (callSlot c.cpu).base := by
    change (prepared stage s).regs.get .rsp-8#64 = _
    rw [argInfo.workspace,before.pointers.workspace,call_base]
  let instruction := linkedCall (delta stage.callee) off
  let data : List DataAccess := [⟨true,ready.regs.get .rsp-8#64,8⟩]
  have permission : PermittedAccesses c.authority ready instruction data := by
    constructor
    · intro p inside
      obtain ⟨j, range, rfl⟩ := inside
      rw [callPC,BitVec.add_assoc,← BitVec.ofNat_add]
      apply rights.code
      change off+j < byteLength selectedInstructions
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
  have here : decodeAt off = some instruction := decoded
  have fetched := fetch_loaded (show loaded selectedInstructions base ready from
    by simpa only [Image.addr, c.pc] using preparedImage.images .wrapper) callPC fit here
  have returned := call_effect base stage off ready callPC argInfo.live target
  have followed : LinkedReplay (family base) c.authority ready [(ready.rip,instruction,data)] final := by
    change LinkedReplay (family base) c.authority ready [_] (entered base stage off ready)
    rw [← returned]
    exact LinkedReplay.step (family := family base) (r := ()) argInfo.live fetched
      (.shared (.call _)) rfl permission (.nil _)
  have path := replay.append followed
  have resolve (o : Operand) : operandAddress s o = (operandRegion (layout c.cpu) o).base := by
    cases o
    · rw [operandAddress,before.pointers.first]; rfl
    · rw [operandAddress,before.pointers.second]; rfl
    · rw [operandAddress,before.pointers.workspace]; rfl
  have regs : AtLeaf (layout c.cpu) stage final := by
    unfold final nestedEntry entered
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have out := argInfo.out
      by_cases unary : stage.callee = .square
      · rw [if_pos unary] at out ⊢
        exact out.trans (resolve _)
      · rw [if_neg unary] at out ⊢
        exact out.trans (resolve _)
    · exact argInfo.left.trans (resolve _)
    · exact fun h => (argInfo.right h).trans (resolve _)
    · exact argInfo.firstPointer.trans before.pointers.first
    · exact argInfo.inputPointer.trans before.pointers.second
    · exact argInfo.resultPointer.trans before.pointers.destination
    · change (ready.regs.set .rsp (ready.regs.get .rsp - 8#64)).get .rsp = _
      rw [Regs.get_set_same, argInfo.workspace, before.pointers.workspace]
  have memory : final.mem = s.mem.writeSize .q (callSlot c.cpu).base (resume base off) := by
    change ready.mem.writeSize .q (ready.regs.get .rsp-8#64) (resume base off) = _
    rw [rsp,show ready.mem = s.mem from argInfo.memory]
  exact ⟨_,path,by simp [length],by rw [seen],regs,persist before.placed path,argInfo.live,rfl,memory⟩

end Crypto.BlsG2Add.X86_64
