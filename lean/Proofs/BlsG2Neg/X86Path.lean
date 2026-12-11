import Proofs.BlsG2Neg.X86Grants

namespace Crypto.BlsG2Neg.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.ChaCha20.X86_64 (execute)

structure Path {base : Val} (c : Invocation base) (a b d : List Event) : Prop where
  enter : Replay wrapperDecoder x86Instructions base c.authority c.cpu beforeCall a (prepared c.cpu)
  field : ∃ trace, Crypto.BlsFp2NegStandard.X86_64.Routes (called c.cpu) c.authority trace ∧ trace.events = b
  finish : Replay wrapperDecoder x86Instructions base c.authority (afterFp2 c.cpu) afterCall d (complete c.cpu)
  actual : LinkedReplay base c.authority c.cpu
    (a ++ [((prepared c.cpu).rip, call, [⟨true, (prepared c.cpu).regs.get .rsp - 8#64, 8⟩])] ++ b ++ d)
    (complete c.cpu)

set_option maxRecDepth 8192 in
theorem native_path {base : Val} (c : Invocation base) (p : Prepared c) (r : Ready c)
    (f : Fp2Returned c) (done : Returned (afterFp2 c.cpu) (complete c.cpu)) :
    ∃ a b d, Path c a b d := by
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have live : (execute beforeCall c.cpu).ms = none := by rw [prefix_effect c.cpu c.live]; exact p.live
  obtain ⟨a, entered⟩ := wrapper_replay prefix_checked pc (c.loadedImage .wrapper) (c.codeRights .wrapper)
    (prefix_grants c) live
  rw [prefix_effect c.cpu c.live] at entered
  have nativeEntry := Replay.linked (r := .wrapper) entered
  have known := nativeEntry.keeps_code (c.codeRights .wrapper) (c.loadedImage .wrapper)
  obtain ⟨_, effect⟩ := fetched_call (prepared c.cpu) p.pc p.live known c.callee_canonical
  have direct := call_replay (authority := c.authority) (prepared c.cpu) p.pc known p.live c.callee_canonical
    (direct_call_grants c p)
  rw [← effect] at direct
  have mainEntry : LinkedReplay base c.authority c.cpu _ (called c.cpu) := nativeEntry.append direct
  have childWrapper := mainEntry.keeps_code (c.codeRights .callee) (c.loadedImage .callee)
  have childLeaf := mainEntry.keeps_code (c.codeRights .coefficient) (c.loadedImage .coefficient)
  have placement : Crypto.BlsFp2NegStandard.X86_64.Placed (called c.cpu) (called c.cpu) c.authority := by
    constructor
    · intro image
      cases image with
      | wrapper =>
        change Crypto.X86_64.FieldReplay.loaded Crypto.BlsFp2NegStandard.x86Instructions (called c.cpu).rip (called c.cpu)
        rw [r.pc]
        exact childWrapper
      | coefficient =>
        change Crypto.X86_64.FieldReplay.loaded Crypto.BlsFpNeg.StandardImage.x86Instructions
          (Crypto.BlsFp2NegStandard.X86_64.calleeAddr (called c.cpu).rip) (called c.cpu)
        rw [r.pc]
        exact childLeaf
    · intro image
      cases image with
      | wrapper =>
        change Crypto.Poly1305.X86_64.CodeAuthority Crypto.BlsFp2NegStandard.x86Instructions
          (called c.cpu).rip c.authority
        rw [r.pc]
        exact ⟨(c.codeRights .callee).code, c.nonWritableCode⟩
      | coefficient =>
        change Crypto.Poly1305.X86_64.CodeAuthority Crypto.BlsFpNeg.StandardImage.x86Instructions
          (Crypto.BlsFp2NegStandard.X86_64.calleeAddr (called c.cpu).rip) c.authority
        rw [r.pc]
        exact ⟨(c.codeRights .coefficient).code, c.nonWritableCode⟩
  obtain ⟨trace, routed, callee⟩ := Crypto.BlsFp2NegStandard.X86_64.run r.boundary placement r.grants
  have linkedCallee := link_callee r.pc callee
  have wrapperLoaded := linkedCallee.keeps_code (c.codeRights .wrapper)
    (mainEntry.keeps_code (c.codeRights .wrapper) (c.loadedImage .wrapper))
  obtain ⟨d, last⟩ := wrapper_replay suffix_checked f.pc wrapperLoaded (c.codeRights .wrapper)
    (suffix_grants c f) (done.live.trans f.live)
  refine ⟨a, trace.events, d, entered, ⟨trace, routed, rfl⟩, last, ?_⟩
  simpa only [List.append_assoc] using (mainEntry.append linkedCallee).append (Replay.linked (r := .wrapper) last)

end Crypto.BlsG2Neg.X86_64
