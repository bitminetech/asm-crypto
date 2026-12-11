import Proofs.Ed25519PointEncode.ARM64NativeFrame

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported

set_option maxRecDepth 12000 in
theorem advanceTail {base : Word} {c : Invocation base} {s start out : State} {before after tick : Nat}
    {env : BorrowEnvironment (borrow base c.cpu) (fun _ => True)}
    {seen : List InstructionObservation} (pre : EncoderTail c s before)
    (path : NativePath base env tick start seen out) (setup : start.mem = s.mem)
    (live : out.status = .Running) (pc : out.pc = base + BitVec.ofNat 64 after)
    (sp : out.sp = s.sp) (platform : Crypto.Poly1305.ARM64.NativeABIFields s out)
    (point : out.readReg64 .x20 = s.readReg64 .x20)
    (destination : out.readReg64 .x19 = s.readReg64 .x19)
    (writes : ∀ ev ∈ seen, ∀ p, (observedAccessEvent ev).writes p → (stackRegion c.cpu).Contains p) :
    EncoderTail c out after := by
  have keeps (p : Word) (hs : readFootprint base c.cpu p) :
      out.mem.cells p = s.mem.cells p := by
    rw [← setup]
    exact path.keepsCells (stackRegion c.cpu).Contains writes p (.inl hs)
      (fun written => c.stackShared p written hs)
  have loaded {program : Program} {r : Region} (fits : r.Valid) (startAt : program.base = r.base)
      (count : program.code.length = r.bytes) (contained : ∀ p, r.Contains p → readFootprint base c.cpu p)
      (original : program.CodeLoaded s.mem) : program.CodeLoaded out.mem := by
    apply codeLoaded_of_cells original
    intro i hi
    rw [startAt]
    exact keeps _ (contained _ (caller_region_contains_offset r fits i (count ▸ hi)))
  have access (p : Word) (held : (borrow base c.cpu).protected p) := path.keepsAccess p held
  refine {
    pc := pc
    live := live
    stack := sp.trans pre.stack
    stackAligned := by change (out.sp &&& 15 == 0) = true; rw [sp]; exact pre.stackAligned
    localsAligned := sp ▸ pre.localsAligned
    platform := platformCompose pre.platform platform
    point := point.trans pre.point
    destination := destination.trans pre.destination
    encoder := loaded c.encoderFits rfl rfl (fun _ h => .inl h) pre.encoder
    multiplier := loaded c.multiplierFits rfl rfl (fun _ h => .inr (.inr (.inl h))) pre.multiplier
    freeze := loaded c.freezeFits rfl rfl (fun _ h => .inr (.inr (.inr (.inl h)))) pre.freeze
    stackRead := fun p h => (access p (.inr (.inl h))).1 (setup ▸ pre.stackRead p h)
    stackWrite := fun p h => (access p (.inr (.inl h))).2.trans (setup ▸ pre.stackWrite p h)
    pointRead := fun p h => (access p (.inl (.inr (.inr (.inr (.inr (.inr h))))))).1 (setup ▸ pre.pointRead p h)
    outputWrite := fun p h => (access p (.inr (.inr h))).2.trans (setup ▸ pre.outputWrite p h)
  }

end Crypto.Ed25519.PointEncode.ARM64
