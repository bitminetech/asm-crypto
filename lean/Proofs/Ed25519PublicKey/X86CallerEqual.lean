import Proofs.Ed25519PublicKey.X86CallerRootReturn
import Proofs.Ed25519PublicKey.X86CallerRootExpansionTrace
import Proofs.Ed25519PublicKey.X86CallerEncodeTraceMatch
import Proofs.Ed25519PublicKey.X86PublicKeyMatchedResult

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

private def PairedReplay (windows : Bool) (base : Val) (a b : Authority) (s t us ut : Cpu) (limit : Nat) : Prop :=
  ∃ es, LinkedReplay windows base a s es us ∧ LinkedReplay windows base b t es ut ∧ es.length ≤ limit

private theorem PairedReplay.append {windows base a b s t xs xt ys yt first second}
    (before : PairedReplay windows base a b s t xs xt first)
    (after : PairedReplay windows base a b xs xt ys yt second) :
    PairedReplay windows base a b s t ys yt (first + second) := by
  obtain ⟨_, ps, pt, psize⟩ := before
  obtain ⟨_, qs, qt, qsize⟩ := after
  exact ⟨_, ps.append qs, pt.append qt, by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
private theorem callerRoot_placement {windows base auth s seed}
    (resources : RootPublicKeyResources windows base auth s) (result : RootPublicKeyResult windows base auth s seed)
    (expand : ExpandPlacement windows (imageBase windows base .expand) auth (publicExpandEntry s)) :
    Nonempty (PublicKeyPlacement windows base auth s) := by
  have entry := resources.expansion.routine.final.copy.update.init.expand.top
  have expanded := (expandOffsets windows base).1.symm ▸ expand
  have mul := (multiplyOffsets windows base).1.symm ▸ result.body.points.full.placement
  have encode := (encodingOffsets windows base).1.symm ▸ result.body.encoder.placement
  exact ⟨⟨publicKeySave_fromEntry entry, publicKeyExpandArgs_fromEntry entry, publicKeyExpandCall_fromEntry entry,
    expanded, result.body.pointDispatch.args, result.body.pointDispatch.call, mul, result.body.encodeArgs,
    result.body.encodeCall, encode, result.restore⟩⟩

set_option maxRecDepth 8192 in
private theorem rootPoint_matched {windows base a b s t seedS seedT}
    (left : RootPublicKeyBodyResult windows base a s seedS)
    (right : RootPublicKeyBodyResult windows base b t seedT)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    PairedReplay windows base a b (publicMultiplyEntry windows s) (publicMultiplyEntry windows t)
      (publicMultiplied windows s) (publicMultiplied windows t) (256 * 262848 + 256) := by
  let ls := left.pointDispatch
  let lt := right.pointDispatch
  have scalar j (bound : j < 256) :
      (mulAdded (mulPrefix (publicMultiplyEntry windows s) j)).regs.get .rbp =
        (mulAdded (mulPrefix (publicMultiplyEntry windows t) j)).regs.get .rbp :=
    (left.points.scalarAddress j bound).trans
      ((congrArg (· - 248#64) stack).trans (right.points.scalarAddress j bound).symm)
  exact pointMul_linkedTracePublic_count left.points.full.placement right.points.full.placement
    left.points.math right.points.math left.points.full.mathReturn right.points.full.mathReturn
    (ls.pc.trans lt.pc.symm) (ls.stack.trans ((congrArg (· - 256#64) stack).trans lt.stack.symm))
    (ls.table.trans lt.table.symm) (ls.output.trans ((congrArg (· - 184#64) stack).trans lt.output.symm))
    ls.live lt.live scalar

set_option maxRecDepth 8192 in
private theorem rootEncoder_matched {windows base a b s t seedS seedT}
    (left : RootPublicKeyBodyResult windows base a s seedS)
    (right : RootPublicKeyBodyResult windows base b t seedT)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (dst : s.regs.get .rsi = t.regs.get .rsi) :
    PairedReplay windows base a b (publicEncodeEntry windows s) (publicEncodeEntry windows t)
      (publicEncoded windows base s) (publicEncoded windows base t) (255 * 8256 + 32768) := by
  let ls := left.encoderDispatch
  let lt := right.encoderDispatch
  have args : EncoderEntryPublicArgs (publicEncodeEntry windows s) (publicEncodeEntry windows t) :=
    ⟨ls.stack.trans ((congrArg (· - 256#64) stack).trans lt.stack.symm), ls.out.trans (dst.trans lt.out.symm),
      ls.source.trans ((congrArg (· - 184#64) stack).trans lt.source.symm)⟩
  have same := callerEncoder_traceMatch left.encoder right.encoder (ls.pc.trans lt.pc.symm) args
  have traces := encoder_linkedTracePublic_count left.encoder.placement right.encoder.placement
    left.encoder.referencePlacement right.encoder.referencePlacement same
  rw [rootEncoderOffset] at traces
  exact traces

private theorem rootPointExit {windows base auth s seed} (body : RootPublicKeyBodyResult windows base auth s seed) :
    (publicMultiplied windows s).rip = base + 53#64 ∧
      (publicMultiplied windows s).regs.get .rsp = s.regs.get .rsp - 248#64 := by
  refine ⟨body.points.full.linkedReturn.trans body.pointDispatch.returnPC, ?_⟩
  rw [show (publicMultiplied windows s).regs.get .rsp = _ from body.points.full.stack, body.pointDispatch.stack]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

def instructionBound : Nat :=
  32 + 13128 + 32 + (256 * 262848 + 256) + 32 + (255 * 8256 + 32768) + 32

set_option maxRecDepth 16384 in
private theorem rootPublicKey_matched {windows base a b s t seedS seedT}
    (ls : RootPublicKeyResult windows base a s seedS) (lt : RootPublicKeyResult windows base b t seedT)
    (ps : PublicKeyPlacement windows base a s) (pt : PublicKeyPlacement windows base b t)
    (cs : PublicKeyEntryMemory base a s) (ct : PublicKeyEntryMemory base b t)
    (hash : ExpandPublicMatch windows (publicExpandEntry s) (publicExpandEntry t))
    (stack : s.regs.get .rsp = t.regs.get .rsp) (dst : s.regs.get .rsi = t.regs.get .rsi) :
    PairedReplay windows base a b s t (publicKeyReturned windows base s) (publicKeyReturned windows base t) instructionBound := by
  let l := ls.body
  let r := lt.body
  have first := publicKey_expandCall_linkedTracePublic_count ps pt cs.start ct.start stack cs.live ct.live cs.expandCanonical
  have expand := expand_linkedTracePublic_count ((expandOffsets windows base).1 ▸ ps.expand)
    ((expandOffsets windows base).1 ▸ pt.expand) hash
  have rootFrame := congrArg (· - 248#64) stack
  have pointCall := publicKey_multiplyCall_linkedTracePublic_count ps pt (l.expanded.pc.trans r.expanded.pc.symm)
    (l.expanded.stack.trans (rootFrame.trans r.expanded.stack.symm)) l.expanded.live r.expanded.live
  have point := rootPoint_matched l r stack
  have exitS := rootPointExit l
  have exitT := rootPointExit r
  have encodeCall := publicKey_encodeCall_linkedTracePublic_count ps pt (exitS.1.trans exitT.1.symm)
    (exitS.2.trans (rootFrame.trans exitT.2.symm)) l.points.full.live r.points.full.live
  have encode := rootEncoder_matched l r stack dst
  have restore := publicKey_return_linkedTracePublic_count ps pt (l.pc.trans r.pc.symm)
    (l.stack.trans (rootFrame.trans r.stack.symm)) l.live r.live
  have front := PairedReplay.append first expand
  have entered := PairedReplay.append front pointCall
  have multiplied := PairedReplay.append entered point
  have dispatched := PairedReplay.append multiplied encodeCall
  have encoded := PairedReplay.append dispatched encode
  exact PairedReplay.append encoded restore

structure ScheduledPublicKeyResult (windows : Bool) (base : Val) (auth : Authority)
    (s : Cpu) (env : Environment (publicKeyScope windows base s))
    (seed : Vector UInt8 32) (events : List Event) (out : Cpu) : Prop where
  execution : MatchedScheduledResult windows base auth s env seed events out
  accesses : ∀ e ∈ events, CallAccess (publicKeyScope windows base s) (ReportedAccess e.1 e.2.1 e.2.2)

private theorem ordinarySchedule {windows base auth s seed events}
    (native : RootPublicKeyResult windows base auth s seed)
    (trace : LinkedReplay windows base auth s events (publicKeyReturned windows base s))
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (env : Environment (publicKeyScope windows base s)) :
    ∃ out, ScheduledPublicKeyResult windows base auth s env seed events out := by
  obtain ⟨out, schedule, answer, abi, platform, shared⟩ := liftResult trace native.answer native.abi geometry rights env
  exact ⟨out, ⟨schedule, answer, abi, platform, shared⟩, trace.borrowed rights⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem publicKey_equalFromLinkedCaller_count {windows base a b s t seedS seedT}
    (memoryS : RootPublicKeyResources windows base a s) (memoryT : RootPublicKeyResources windows base b t)
    (linkS : RootReturnResources a s) (linkT : RootReturnResources b t)
    (gs : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (gt : CallerGeometry (x86Profile windows) base (t.regs.get .rsp) (t.regs.get .rdi) (t.regs.get .rsi))
    (rightsS : ScopedAuthority (publicKeyScope windows base s) a)
    (rightsT : ScopedAuthority (publicKeyScope windows base t) b)
    (bytesS : ∀ j : Fin 32, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j.val) = seedS[j.val].toBitVec)
    (bytesT : ∀ j : Fin 32, t.mem.read (t.regs.get .rdi + BitVec.ofNat 64 j.val) = seedT[j.val].toBitVec)
    (envS : Environment (publicKeyScope windows base s)) (envT : Environment (publicKeyScope windows base t))
    (stack : s.regs.get .rsp = t.regs.get .rsp) (src : s.regs.get .rdi = t.regs.get .rdi)
    (dst : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ events outS outT, ScheduledPublicKeyResult windows base a s envS seedS events outS ∧
      ScheduledPublicKeyResult windows base b t envT seedT events outT ∧ events.length ≤ instructionBound := by
  let es := memoryS.expansion
  let et := memoryT.expansion
  let entryS := es.routine.final.copy.update.init.expand
  let entryT := et.routine.final.copy.update.init.expand
  have ls := rootPublicKey_fromMemory memoryS linkS gs rightsS bytesS
  have lt := rootPublicKey_fromMemory memoryT linkT gt rightsT bytesT
  obtain ⟨xs⟩ := rootExpand_placement es gs rightsS bytesS ls.body.expanded
  obtain ⟨xt⟩ := rootExpand_placement et gt rightsT bytesT lt.body.expanded
  obtain ⟨ps⟩ := callerRoot_placement memoryS ls xs
  obtain ⟨pt⟩ := callerRoot_placement memoryT lt xt
  have ds := publicKeyHash_seedFromCaller entryS gs rightsS bytesS
  have dt := publicKeyHash_seedFromCaller entryT gt rightsT bytesT
  have hash := rootSHA_traceMatch es et ds dt gs gt stack
  have expand := rootExpand_traceMatch es et ls.body.expanded lt.body.expanded hash stack src
  obtain ⟨events, runS, runT, cost⟩ := rootPublicKey_matched ls lt ps pt entryS.top entryT.top expand stack dst
  obtain ⟨outS, lawS⟩ := ordinarySchedule ls runS gs rightsS envS
  obtain ⟨outT, lawT⟩ := ordinarySchedule lt runT gt rightsT envT
  exact ⟨events, outS, outT, lawS, lawT, cost⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem publicKey_equalFromLinkedCaller {windows base a b s t seedS seedT}
    (memoryS : RootPublicKeyResources windows base a s) (memoryT : RootPublicKeyResources windows base b t)
    (linkS : RootReturnResources a s) (linkT : RootReturnResources b t)
    (gs : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (gt : CallerGeometry (x86Profile windows) base (t.regs.get .rsp) (t.regs.get .rdi) (t.regs.get .rsi))
    (rightsS : ScopedAuthority (publicKeyScope windows base s) a)
    (rightsT : ScopedAuthority (publicKeyScope windows base t) b)
    (bytesS : ∀ j : Fin 32, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j.val) = seedS[j.val].toBitVec)
    (bytesT : ∀ j : Fin 32, t.mem.read (t.regs.get .rdi + BitVec.ofNat 64 j.val) = seedT[j.val].toBitVec)
    (envS : Environment (publicKeyScope windows base s)) (envT : Environment (publicKeyScope windows base t))
    (stack : s.regs.get .rsp = t.regs.get .rsp) (src : s.regs.get .rdi = t.regs.get .rdi)
    (dst : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ events outS outT, ScheduledPublicKeyResult windows base a s envS seedS events outS ∧
      ScheduledPublicKeyResult windows base b t envT seedT events outT := by
  obtain ⟨events, outS, outT, lawS, lawT, _⟩ := publicKey_equalFromLinkedCaller_count memoryS memoryT linkS linkT
    gs gt rightsS rightsT bytesS bytesT envS envT stack src dst
  exact ⟨events, outS, outT, lawS, lawT⟩

end Crypto.Ed25519.PublicKey.X86_64
