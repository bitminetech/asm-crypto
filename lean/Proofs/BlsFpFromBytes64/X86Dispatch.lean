import Proofs.BlsFpFromBytes64.X86Observed
import Proofs.BlsFpFromBytes64.X86Fragments

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.FrFromDigest.X86_64 (DataGrants observe)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch_loaded)

def nestedLink (s : Cpu) : Region := regionSlice (stack s) 56 8

theorem nested_base (s : Cpu) : (nestedLink s).base = s.regs.get .rsp - 208#64 := by
  rw [nestedLink, stack, stackRegion_slice _ _ _ _ (by decide)]

structure Pointers (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp - 200#64
  destination : t.regs.get .rbx = s.regs.get .rsi

def args (i : Stage) (s : Cpu) := execute i.arguments s

def entered (i : Stage) (s : Cpu) : Cpu := step i.call (args i s)

theorem Stage.callee_address (i : Stage) (base : Val) :
    i.callee.address base = base + BitVec.ofInt 64 i.delta := by cases i <;> rfl

theorem Stage.resume (i : Stage) (base : Val) :
    base + BitVec.ofNat 64 i.callOffset + 5#64 = base + BitVec.ofNat 64 (i.callOffset + 5) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem Stage.exact_destination (i : Stage) (base : Val) :
    base + BitVec.ofNat 64 i.callOffset + 5#64 + BitVec.ofInt 64 (i.delta - (i.callOffset + 5)) =
      i.callee.address base := by
  rw [i.callee_address, i.resume, BitVec.add_assoc]
  congr 1
  cases i <;> decide +kernel

private theorem argument_grants (i : Stage) (a : Authority) (s : Cpu) :
    DataGrants a i.arguments s := by
  cases i <;>
    exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

def callData (s : Cpu) : List Crypto.ARM64.Imported.DataAccess := [⟨true, s.regs.get .rsp - 8#64, 8⟩]

def DispatchTrace (i : Stage) (s : Cpu) (events : List Event) : Prop :=
  ∃ argsEvents, observe i.arguments s = some argsEvents ∧
    events = argsEvents ++ [((args i s).rip, i.call, callData (args i s))]

structure Entered (i : Stage) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = i.callee.address base
  rsp : t.regs.get .rsp = s.regs.get .rsp - 8#64
  left : t.regs.get .rdi = (i.values base s).1
  right : t.regs.get .rsi = (i.values base s).2.1
  output : t.regs.get .rdx = (i.values base s).2.2
  saved : t.regs.get .rbx = s.regs.get .rbx
  mem : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (i.callOffset + 5))
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4800000 in
theorem route_call {base : Val} (c : Invocation profile base) (i : Stage) {s : Cpu}
    (fixed : Pointers c.cpu s) (pc : s.rip = base + BitVec.ofNat 64 i.setupOffset) (live : s.ms = none)
    (code : Crypto.X86_64.FieldReplay.loaded x86Instructions base s) :
    ∃ events, LinkedReplay (family profile base) c.authority s events (entered i s) ∧
      Entered i base s (entered i s) ∧ DispatchTrace i s events := by
  let before := args i s
  have prep := prepare i base s live pc
  have beforeLive : before.ms = none := prep.live.trans live
  have cursor : before.rip = base + BitVec.ofNat 64 i.callOffset := prep.pc
  obtain ⟨_, argsRun⟩ := wrapper_replay (stage_checked i) pc code (c.codeAuthority .wrapper)
    (argument_grants i c.authority s) beforeLive
  have argsLinked := wrapper_family (p := profile) argsRun
  have wrapperCode := c.codeAuthority .wrapper
  have atCode := argsLinked.keeps_code ⟨wrapperCode.code, wrapperCode.separate⟩ code
  have fits : i.callOffset < 2 ^ 64 := by cases i <;> decide
  have fetched := fetch_loaded atCode cursor fits (branch_checked i)
  have linkAt : before.regs.get .rsp - 8#64 = (nestedLink c.cpu).base := by
    rw [show before.regs.get .rsp = _ from prep.stack, fixed.stack, nested_base, BitVec.sub_sub]
    rfl
  have linkValid : (nestedLink c.cpu).Valid :=
    regionSlice_valid _ _ _ c.stackValid (by change _ ≤ 264; decide)
  have writable (p : Val) (hit : (nestedLink c.cpu).Contains p) :
      canonical p = true ∧ c.authority.writable p :=
    c.writeStack p (regionSlice_inside _ _ _ c.stackValid (by change _ ≤ 264; decide) p hit)
  have data : PermittedAccesses c.authority before i.call (callData before) := by
    constructor
    · rintro _ ⟨j, index, rfl⟩
      change j < 5 at index
      rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (c.codeAuthority .wrapper).code _ (by cases i <;> simp only [Stage.callOffset] <;> change _ < 226 <;> omega)
    · rintro _ member _ ⟨j, index, rfl⟩
      rcases List.mem_singleton.mp member with rfl
      change j < 8 at index
      rw [linkAt]
      exact writable _ (caller_region_contains_offset _ linkValid _ index)
  have target : canonical (before.rip + 5#64 + BitVec.ofInt 64 (i.delta - (i.callOffset + 5))) = true := by
    rw [cursor, i.exact_destination]
    have nz : 0 < Crypto.Keccak256.byteLength (i.callee.bytes profile) := by cases i <;> cases profile <;> decide +kernel
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using ((c.codeAuthority i.callee).code 0 nz).1
  have branch : LinkedReplay (family profile base) c.authority before [(before.rip, i.call, callData before)] (entered i s) := by
    exact .step (family := family profile base) (r := Image.wrapper) beforeLive fetched (.call _) rfl data (.nil _)
  refine ⟨_, argsLinked.append branch, ?_, ⟨_, replay_observes argsRun, rfl⟩⟩
  rw [entered, Stage.call, callAt, step_call_rel _ beforeLive target]
  constructor <;>
    simp [prep.pc, i.resume, before, prep.stack, prep.saved, prep.output,
      prep.left, prep.right, prep.memory, prep.live, live, args, Regs.get_set_same, Regs.get_set_ne]
  simpa only [i.resume] using i.exact_destination base

end Crypto.BlsFpFromBytes64.X86_64
