import Proofs.P256PointLoad.X86Ranges

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted popData)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset returnSlots return_run restoredState
  restored_stack_and_link restored_register restored_status restored_live frame_saved_word)

set_option maxRecDepth 19000
set_option maxHeartbeats 9000000

structure Returned (initial body out : Cpu) : Prop where
  stack : out.regs.get .rsp = initial.regs.get .rsp + 8#64
  pc : out.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  restored : ∀ i : Fin 6, out.regs.get (savedReg i) = initial.regs.get (savedReg i)
  memory : out.mem = body.mem
  status : out.regs.get .rax = body.regs.get .rax
  live : out.ms = none

private theorem caller_link {base : Val} {c : Invocation base} {s : Cpu} {events}
    (path : LinkedReplay (family base) c.authority c.cpu events s) :
    s.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  have hit : (returnAt c.cpu).Contains (c.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
    caller_region_contains_offset _ c.readReturn.valid j hj
  have held : (borrowScope base c.cpu).shared (c.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
    .inr (.inr (.inr hit))
  exact path.keeps_unwritable _ (fun right => c.separated _ (c.permissions.write _ right) held)

private theorem frame_reads {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s) :
    ∀ event ∈ popData returnSlots (s.regs.get .rsp + 136#64), DataPermitted c.authority event := by
  let offsets : List Nat := [192, 200, 208, 216, 224, 232]
  have slots : popData returnSlots (s.regs.get .rsp + 136#64) =
      offsets.map (fun off => ⟨false, (stackAt c.cpu).base + BitVec.ofNat 64 off, 8⟩) ++
        [⟨false, (returnAt c.cpu).base, 8⟩] := by
    rw [engine.stack]
    simp [offsets, returnSlots, popData, Crypto.Poly1305.X86_64.readWord, stackAt, returnAt,
      BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceAdd]
  rw [slots]
  intro event member
  rcases List.mem_append.mp member with localArea | link
  · obtain ⟨offset, found, rfl⟩ := List.mem_map.mp localArea
    have each : ∀ off ∈ offsets, off + 8 ≤ 240 := by decide +kernel
    exact permits_read c.readStack offset 8 (each offset found)
  · obtain rfl := List.mem_singleton.mp link
    simpa using permits_read c.readReturn 0 8 (by change 8 ≤ 8; decide)

def leaveTrace (s : Cpu) : List Crypto.X86_64.Event := parentTrace leave s

theorem leave_observed {base : Val} {c : Invocation base} {s : Cpu} {trace} (history : LinkedReplay (family base) c.authority c.cpu trace s)
    (engine : Engine c s) (site : s.rip = base + 494#64) :
    LinkedReplay (family base) c.authority s (leaveTrace s) (execute leave s) ∧ Returned c.cpu s (execute leave s) := by
  have linkAt : s.regs.get .rsp + 136#64 + 48#64 = c.cpu.regs.get .rsp := by
    rw [engine.stack, BitVec.add_assoc, show 136#64 + 48#64 = 184#64 from rfl, BitVec.sub_add_cancel]
  have link := caller_link history
  have target : canonical (s.mem.readSize .q (s.regs.get .rsp + 136#64 + 48#64)) = true := by
    rw [linkAt, link]
    exact c.returnCanonical
  have fetch : Crypto.Poly1305.X86_64.CodeAuthority frameImage base c.authority :=
    ⟨(c.executable .parent).code, (c.executable .parent).separate⟩
  obtain ⟨events, replay⟩ := epilogue_replay site engine.running (engine.images .parent) fetch target (frame_reads engine)
  refine ⟨?_, ?_⟩
  · unfold leaveTrace
    rw [← parent_trace replay]
    exact parent_linked replay
  rw [show execute leave s = restoredState s 136#64 7 from return_run s 136#64 7 engine.running target]
  obtain ⟨stack, pc, memory⟩ := restored_stack_and_link s 136#64 7
  refine ⟨?_, ?_, ?_, memory, restored_status _ _ _, (restored_live _ _ _).trans engine.running⟩
  · rw [stack, engine.stack]
    bv_omega
  · rw [pc, linkAt, link]
  · intro i
    rw [restored_register]
    have baseAddress : s.regs.get .rsp + 136#64 = savedBase c.cpu := by
      rw [engine.stack]
      change c.cpu.regs.get .rsp - 184#64 + 136#64 = c.cpu.regs.get .rsp - 48#64
      bv_omega
    rw [baseAddress]
    have current : s.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
        (Crypto.HMACSHA256.X86_64.enteredFrame .finish c.cpu).mem.readSize .q
          (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hj
      apply engine.saved
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have bound : savedOffset i ≤ 40 := by
        have checked : ∀ index : Fin 6, savedOffset index ≤ 40 := by decide +kernel
        exact checked i
      exact caller_region_contains_offset (savedAt c.cpu) (saved_valid c) _ (by change savedOffset i + j < 48; omega)
    exact current.trans (frame_saved_word .finish c.cpu i)

theorem leave_linked {base : Val} {c : Invocation base} {s : Cpu} {trace} (history : LinkedReplay (family base) c.authority c.cpu trace s)
    (engine : Engine c s) (site : s.rip = base + 494#64) :
    ∃ events, LinkedReplay (family base) c.authority s events (execute leave s) ∧ Returned c.cpu s (execute leave s) :=
  ⟨_, leave_observed history engine site⟩

theorem bad_tag_return {base : Val} (c : Invocation base)
    (tag : c.cpu.mem.read (inputAt c.cpu).base ≠ 4#8) :
    ∃ events, LinkedReplay (family base) c.authority c.cpu events (execute leave (tagDispatch c.cpu)) ∧
      Returned c.cpu (tagDispatch c.cpu) (execute leave (tagDispatch c.cpu)) ∧
      (execute leave (tagDispatch c.cpu)).regs.get .rax = 5#64 := by
  obtain ⟨entry, first, engine, site⟩ := started c
  rw [if_neg tag] at site
  obtain ⟨last, after, returned⟩ := leave_linked first engine site
  have canonicalTarget : canonical (c.cpu.rip + 494#64) = true := by
    rw [c.entry]
    exact ((c.executable .parent).code 494 (by decide +kernel)).1
  have status := (tag_dispatch_effect c.cpu c.live (tag_away c) canonicalTarget).status
  exact ⟨entry ++ last, first.append after, returned, returned.status.trans status⟩

end Crypto.P256.PointLoad.X86_64
