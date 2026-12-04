import Proofs.BlsG1Neg.X86Grants

namespace Crypto.BlsG1Neg.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinate_valid coordinate_inside)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.ChaCha20.X86_64 (execute)

abbrev fpProgram := Crypto.BlsFpNeg.X86_64.program

structure Path {base : Val} (c : Invocation base) (a b d : List Event) : Prop where
  enter : Replay wrapperDecoder x86Instructions base c.authority c.cpu beforeCall a (prepared c.cpu)
  field : Crypto.BlsFpNeg.X86_64.Replay Crypto.BlsFpNeg.x86Instructions (calleeBase base)
    c.authority (called c.cpu) fpProgram b (afterFp c.cpu)
  finish : Replay wrapperDecoder x86Instructions base c.authority (afterFp c.cpu) afterCall d (complete c.cpu)
  actual : LinkedReplay base c.authority c.cpu
    (a ++ [((prepared c.cpu).rip, call, [⟨true, (prepared c.cpu).regs.get .rsp - 8#64, 8⟩])] ++ b ++ d)
    (complete c.cpu)

theorem callee_grants {base : Val} (c : Invocation base) (r : Ready c) :
    Crypto.BlsFpNeg.X86_64.Grants (calleeBase base) c.authority (called c.cpu) := by
  refine ⟨c.calleeRights.code, ?_, ?_, ?_, ?_⟩
  · intro j hj
    change canonical ((called c.cpu).regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((called c.cpu).regs.get .rsi + BitVec.ofNat 64 j)
    rw [r.source]
    exact c.permitsRead _ (.inl (coordinate_inside c.sourceExtent 1
      (caller_region_contains_offset _ (coordinate_valid c.sourceExtent 1) _ hj)))
  · intro j hj
    exact c.permitsRead _ (.inr (.inr (.inr (caller_region_contains_offset _ c.fpModulusExtent _ hj))))
  · intro j hj
    change canonical ((called c.cpu).regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      c.authority.writable ((called c.cpu).regs.get .rdi + BitVec.ofNat 64 j)
    rw [r.destination]
    exact c.permitsWrite _ (.inl (coordinate_inside c.destinationExtent 1
      (caller_region_contains_offset _ (coordinate_valid c.destinationExtent 1) _ hj)))
  · intro j hj
    change canonical ((called c.cpu).regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((called c.cpu).regs.get .rsp + BitVec.ofNat 64 j)
    rw [r.stack]
    exact c.permitsRead _ (.inr (.inr (.inl (call_slot_inside (caller_region_contains_offset _ c.call_slot _ hj)))))

set_option maxRecDepth 8192 in
theorem native_path {base : Val} (c : Invocation base) (p : Prepared c) (r : Ready c)
    (f : FpReturned c) (done : Returned (afterFp c.cpu) (complete c.cpu)) :
    ∃ a b d, Path c a b d := by
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have live : (execute beforeCall c.cpu).ms = none := by rw [prefix_effect c.cpu c.live]; exact p.live
  obtain ⟨a, entered⟩ := wrapper_replay prefix_checked pc c.wrapperLoaded c.wrapperRights (prefix_grants c) live
  rw [prefix_effect c.cpu c.live] at entered
  have nativeEntry := Replay.linked (r := .wrapper) entered
  have known := nativeEntry.keeps_code c.wrapperRights c.wrapperLoaded
  obtain ⟨_, effect⟩ := fetched_call (prepared c.cpu) p.pc p.live known c.callee_canonical
  have direct := call_replay (authority := c.authority) (prepared c.cpu) p.pc known p.live c.callee_canonical
    (direct_call_grants c p)
  rw [← effect] at direct
  have mainEntry := nativeEntry.append direct
  have calleeLoaded := mainEntry.keeps_code c.calleeRights c.calleeLoaded
  obtain ⟨b, callee⟩ := Crypto.BlsFpNeg.X86_64.path r.pc calleeLoaded r.live (callee_grants c r) c.nonWritableCode
  have linkedCallee := Replay.linked (r := .callee) callee
  have wrapperLoaded := linkedCallee.keeps_code c.wrapperRights (mainEntry.keeps_code c.wrapperRights c.wrapperLoaded)
  obtain ⟨d, last⟩ := wrapper_replay suffix_checked f.pc wrapperLoaded c.wrapperRights
    (suffix_grants c f) (done.live.trans f.live)
  exact ⟨a, b, d, entered, callee, last, (mainEntry.append linkedCallee).append (Replay.linked (r := .wrapper) last)⟩

end Crypto.BlsG1Neg.X86_64
