import Proofs.KzgFrFromU64.X86Grants

namespace Crypto.Kzg.FrFromU64.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)

def edgeEvents (s : Cpu) : List Event :=
  [((entered s).rip, call, [⟨true, (entered s).regs.get .rsp - 8#64, 8⟩])]

structure Path {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (early middle late : List Event) : Prop where
  entry : Replay wrapperDecoder x86Instructions base c.authority c.cpu beforeCall early (entered c.cpu)
  child : Crypto.Kzg.FrMul.X86_64.Replay (multiplyBase base) c.authority (called c.cpu)
    Crypto.Kzg.FrMul.X86_64.program middle (multiplied c.cpu)
  tail : Replay wrapperDecoder x86Instructions base c.authority (multiplied c.cpu) afterCall late (finished c.cpu)
  linked : LinkedReplay base c.authority c.cpu (early ++ edgeEvents c.cpu ++ middle ++ late) (finished c.cpu)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem Invocation.path {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : ∃ early middle late, Path c early middle late := by
  have e := entry_effect c.cpu c.live
  have atEntry : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have ready := entry_ready c.cpu c.live
  have atCall : (entered c.cpu).rip = base + 46#64 := ready.pc.trans (congrArg (· + 46#64) c.pc)
  obtain ⟨early, ran⟩ := wrapper_replay prefix_checked atEntry c.code c.wrapperCode c.entry_grants
    (e ▸ ready.live)
  rw [e] at ran
  let first := wrapper_linked ran
  have edge := call_replay (entered c.cpu) atCall (first.keeps_code c.wrapperCode c.code) ready.live
    c.target c.edge_grant
  have jump : LinkedReplay base c.authority (entered c.cpu) (edgeEvents c.cpu) (called c.cpu) := by
    have effect := step_call (entered c.cpu) atCall ready.live c.target
    rw [called, effect]
    exact edge
  have pre := first.append jump
  have childImage := pre.keeps_code c.calleeCode c.multiplyImage
  have childGrant : Crypto.Poly1305.X86_64.CodeAuthority Crypto.Kzg.FrMul.x86Instructions
      (multiplyBase base) c.authority := ⟨c.calleeCode.code, c.calleeCode.separate⟩
  have childPC : (called c.cpu).rip = multiplyBase base + BitVec.ofNat 64 0 := by simpa using c.ready.pc
  obtain ⟨middle, inside⟩ := Crypto.Kzg.FrMul.X86_64.fragment_replay
    Crypto.Kzg.FrMul.X86_64.image_checked childPC childImage childGrant
    (Crypto.Kzg.FrMul.X86_64.call_grants c.mul_inputs c.mul_grants) c.mul_result.live
  have mid := pre.append (multiply_linked inside)
  have tailPC : (multiplied c.cpu).rip = base + BitVec.ofNat 64 (x86CallOffset + 5) := c.return_site
  obtain ⟨late, final⟩ := wrapper_replay suffix_checked tailPC (mid.keeps_code c.wrapperCode c.code)
    c.wrapperCode c.tail_grants c.return_facts.live
  exact ⟨early, middle, late, ran, inside, final, by
    simpa only [List.append_assoc] using mid.append (wrapper_linked final)⟩

private theorem wrapper_observe {base : Val} {authority : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Replay wrapperDecoder x86Instructions base authority s ops events t) :
    observe ops s = some events := by
  induction run with
  | nil => rfl
  | step _ _ _ access _ _ ih => simp [observe, access, ih]

def SamePublic {base : Val} {leftScope rightScope : Cpu → Crypto.Baseline.BorrowScope}
    (a : Invocation base leftScope) (b : Invocation base rightScope) : Prop :=
  stack a.cpu = stack b.cpu ∧ (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧
    a.cpu.mem.readSize .q (stack a.cpu) = b.cpu.mem.readSize .q (stack b.cpu)

set_option maxRecDepth 18000 in
theorem public_trace {base : Val} {leftScope rightScope : Cpu → Crypto.Baseline.BorrowScope}
    {a : Invocation base leftScope} {b : Invocation base rightScope} (same : SamePublic a b)
    {a₀ a₁ a₂ b₀ b₁ b₂ : List Event} (left : Path a a₀ a₁ a₂) (right : Path b b₀ b₁ b₂) :
    a₀ ++ edgeEvents a.cpu ++ a₁ ++ a₂ = b₀ ++ edgeEvents b.cpu ++ b₁ ++ b₂ := by
  have first := wrapper_observe left.entry
  have other := wrapper_observe right.entry
  rw [observe_entry _ a.live, a.pc, show a.cpu.regs.get .rsp = b.cpu.regs.get .rsp from same.1] at first
  rw [observe_entry _ b.live, b.pc] at other
  have prefixSame := (Option.some.inj first).symm.trans (Option.some.inj other)
  have edge : edgeEvents a.cpu = edgeEvents b.cpu := by
    have p := entry_ready a.cpu a.live
    have q := entry_ready b.cpu b.live
    simp only [edgeEvents, p.pc, q.pc, p.stack, q.stack, a.pc, b.pc, locals, same.1]
  have spLocal : locals a.cpu = locals b.cpu := congrArg (· - 88#64) same.1
  have spNested : nestedEntry a.cpu = nestedEntry b.cpu := congrArg (· - 96#64) same.1
  have sameMul : Crypto.Kzg.FrMul.X86_64.PublicPointers (called a.cpu) (called b.cpu) :=
    ⟨a.ready.stack.trans (spNested.trans b.ready.stack.symm),
      a.ready.destination.trans (same.2.1.trans b.ready.destination.symm),
      a.ready.left.trans (spLocal.trans b.ready.left.symm), a.ready.right.trans b.ready.right.symm⟩
  have middle := left.child.observes.trans
    ((Crypto.Kzg.FrMul.X86_64.public_trace a.mul_inputs b.mul_inputs sameMul).trans right.child.observes.symm)
  have tail := wrapper_observe left.tail
  have tailB := wrapper_observe right.tail
  rw [observe_tail _ a.mul_result.live, a.return_site, a.return_stack, spLocal] at tail
  rw [observe_tail _ b.mul_result.live, b.return_site, b.return_stack] at tailB
  have suffixSame := (Option.some.inj tail).symm.trans (Option.some.inj tailB)
  rw [prefixSame, edge, middle, suffixSame]

end Crypto.Kzg.FrFromU64.X86_64
