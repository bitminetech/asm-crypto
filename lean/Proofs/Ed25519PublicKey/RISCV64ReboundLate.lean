import Proofs.Ed25519PublicKey.RISCV64ReboundPointTrace
import Proofs.Ed25519PublicKey.RISCV64ReboundPointNative
import Proofs.Ed25519PublicKey.RISCV64ReboundEncoderResult
import Proofs.Ed25519PublicKey.RISCV64ReboundPointRootFrame
import Proofs.Ed25519PublicKey.RISCV64ReboundEncoderRootFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (reservedStack savedBase PublicFlow)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey (CallerGeometry basePoint linkedBasePoint pruneScalar scalarMul reference)
open Crypto.Reference.SHA512Block (hashSeed)
open Crypto.X25519.Invert (exponentWord)
open Crypto.SHA512Block.RISCV64 (wordOffset)

structure ReboundLateResources (s : CPU) : Prop where
  entry : PublicKeyEntryMemory s
  geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5)
  frame : PointByteArea s (s.reg 2#5 - 1664#64) 1664
  point : CallerText pointMulInstructions (s.pc + 2752#64) 386 s
  rounds : PointRoundMemory (s.pc + 2752#64) ((s.reg 2#5 - 1664#64) + 864#64)
    ((s.reg 2#5 - 1664#64) + 1360#64) s
  pointLiteralRAM : RAMWindow (s.pc + 6448#64) 128
  pointLiteralAligned : (s.pc + 6448#64).toNat % 8 = 0
  pointLiteralRead : ∀ i < 16, s.mem.canRead (s.pc + 6448#64 + wordOffset i) 8 = true
  pointLiteral : pointAt s (s.pc + 6448#64) = linkedBasePoint
  pointReadOnly : ∀ j : Fin 128, ((s.mem.perm (s.pc + 6448#64 + BitVec.ofNat 64 j.val)).w &&
      !(s.mem.perm (s.pc + 6448#64 + BitVec.ofNat 64 j.val)).x) = false
  encoder : ReboundEncoderImages s
  output : EncodeDestination s (s.reg 11#5)
  exponent : ∀ i : Fin 4, s.mem.read64 (s.pc + 6152#64 + BitVec.ofNat 64 (8 * i.val)) = exponentWord i.val
  exponentReadOnly : ∀ i : Fin 4, ∀ j : Fin 8,
    let b := s.pc + 6152#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    ((s.mem.perm b).w && !(s.mem.perm b).x) = false

structure ReboundPointStage (root expanded : CPU) (seed : Vector UInt8 32) (scope : BorrowScope) : Prop where
  view : ReboundPointView root expanded seed
  run : CallerPointMulRun scope root (reboundPointEntry expanded)
  encoding : ReboundEncoderView root (reboundEncodeEntry (mulReturned (reboundPointEntry expanded)))
  ref : (pointAt (mulReturned (reboundPointEntry expanded)) (root.reg 2#5 - 240#64)).point =
    scalarMul basePoint 256 (pruneScalar (hashSeed seed))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem reboundLate_point {s expanded : CPU} {scope : BorrowScope} {seed : Vector UInt8 32}
    (r : ReboundLateResources s)
    (expandedView : FullExpansionResult (publicKeyExpandEntry s) expanded seed)
    (rights : ScopedPermissions scope s.mem)
    (prior : BorrowedPhase scope.protected s (reboundPointEntry expanded)) :
    ReboundPointStage s expanded seed scope := by
  have view := reboundPointView expandedView
  have mem : PointMulEntryMemory (reboundPointEntry expanded) := by
    obtain ⟨_, pre⟩ := prior
    exact reboundPoint_fromRootMemory r.entry view pre r.point r.pointLiteralRAM r.pointLiteralAligned r.pointLiteralRead
  have snap := reboundPoint_snapshot view r.geometry
  have native := reboundPointMul_run view mem prior rights r.frame r.rounds snap r.entry.pcEven
  exact ⟨view, native, reboundEncoderView expandedView view native,
    reboundPoint_reference view r.geometry prior r.pointReadOnly r.pointLiteral native⟩

def reboundMultiplied (expanded : CPU) := mulReturned (reboundPointEntry expanded)
def reboundEncoded (expanded : CPU) := encodeReturned (reboundEncodeEntry (reboundMultiplied expanded))

private theorem reboundEncoderCallerPC {s expanded : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (native : ReboundPointStage s expanded seed scope) : (reboundMultiplied expanded).pc = s.pc + 54#64 := by
  obtain ⟨_, _, _, _, abi, _⟩ := native.run
  exact abi.returns.trans native.view.link

private theorem publicEncodeInput {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (dst : s.reg 8#5 = t.reg 8#5) : PublicFlow [0, 2, 8] s t := by
  refine ⟨pc, ?_⟩
  intro r used
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at used
  rcases used with rfl | rfl | rfl
  · exact (reg_zero s).trans (reg_zero t).symm
  · exact sp
  · exact dst

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reboundLate_encodeCall {s t x y : CPU} {seedS seedT : Vector UInt8 32} {scope : BorrowScope}
    (a : ReboundLateResources s) (b : ReboundLateResources t)
    (l : ReboundPointStage s x seedS scope) (r : ReboundPointStage t y seedT scope)
    (ls : ScopedPermissions scope s.mem) (rs : ScopedPermissions scope t.mem)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) (dst : s.reg 11#5 = t.reg 11#5) :
    ∃ es,
      BorrowedSailTrace scope.protected (reboundMultiplied x) es (reboundEncodeEntry (reboundMultiplied x)) ∧
      BorrowedSailTrace scope.protected (reboundMultiplied y) es (reboundEncodeEntry (reboundMultiplied y)) ∧
      PublicFlow [0, 1, 2, 10, 11] (reboundEncodeEntry (reboundMultiplied x)) (reboundEncodeEntry (reboundMultiplied y)) ∧
      es.length ≤ 128 := by
  obtain ⟨_, _, _, _, _, p⟩ := l.run
  obtain ⟨_, _, _, _, _, q⟩ := r.run
  have ltext : CallerText publicKeyInstructions s.pc 96 s := ⟨a.entry.text, a.entry.textRAM, a.entry.executable, by decide +kernel⟩
  have rtext : CallerText publicKeyInstructions s.pc 96 t :=
    pc.symm ▸ (show CallerText publicKeyInstructions t.pc 96 t from
      ⟨b.entry.text, b.entry.textRAM, b.entry.executable, by decide +kernel⟩)
  have pcS := reboundEncoderCallerPC l
  have pcT := reboundEncoderCallerPC r
  have da := reboundEncode_arguments (reboundMultiplied x)
  have db := reboundEncode_arguments (reboundMultiplied y)
  have spS := (da.2.2.1.symm.trans l.encoding.stack)
  have spT := (db.2.2.1.symm.trans r.encoding.stack)
  have same := publicEncodeInput (pcS.trans ((congrArg (· + 54#64) pc).trans pcT.symm))
    (spS.trans ((congrArg (fun w : Addr => w - 304#64) sp).trans spT.symm))
    (da.1.symm.trans (l.encoding.dest.trans (dst.trans (r.encoding.dest.symm.trans db.1))))
  obtain ⟨_, pa⟩ := p
  obtain ⟨_, pb⟩ := q
  have even : (reboundMultiplied x).pc.toNat % 2 = 0 := by rw [pcS]; exact forwardEven _ _ a.entry.pcEven (by decide)
  exact reboundEncode_matched (ltext.native pa) (rtext.native pb)
    (ls.preserved pa.permissions) (rs.preserved pb.permissions) pcS even same

structure ReboundLateEncoder (root input : CPU) (seed : Vector UInt8 32) (scope : BorrowScope) where
  run : CallerEncodeResult scope input
  proof : ReboundEncoderResult input
  answer : fieldAt (encodeReturned input) (root.reg 11#5) = reference seed

private theorem callEncodingPoint (s : CPU) (p : Addr)
    (arg : (reboundEncodeEntry s).reg 11#5 = p) :
    encodingPoint (reboundEncodeEntry s) = pointAt s p := by
  unfold encodingPoint
  rw [arg]
  apply pointAt_agrees
  intro j
  exact congrArg (fun (m : Arm64.Memory) => m.cells (p + BitVec.ofNat 64 j.val)) (reboundEncode_arguments s).2.2.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem reboundLate_encoder {s expanded : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (r : ReboundLateResources s) (p : ReboundPointStage s expanded seed scope)
    (rights : ScopedPermissions scope s.mem)
    (path : BorrowedPhase scope.protected s (reboundEncodeEntry (reboundMultiplied expanded))) :
    Nonempty (ReboundLateEncoder s (reboundEncodeEntry (reboundMultiplied expanded)) seed scope) := by
  let parent := reboundMultiplied expanded
  let enc := reboundEncodeEntry parent
  have view := p.encoding
  let memory := reboundEncoderMemory r.encoder r.output r.frame r.entry.pcEven path
    view.pc view.stack view.point view.dest
  have run := callerEncode_fromMemory memory (rights.preserved path.permissions)
  obtain ⟨native⟩ := reboundEncoder_result view r.geometry r.entry.pcEven path run r.exponentReadOnly r.exponent
  have address : enc.reg 11#5 = s.reg 2#5 - 240#64 := by
    rw [show enc.reg 11#5 = _ from view.point, reservedStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have point := (congrArg Crypto.Ed25519.PublicKey.PointWords.point (callEncodingPoint parent _ address)).trans p.ref
  have data := (congrArg (fun addr => fieldAt (encodeReturned enc) addr) view.dest.symm).trans native.output
  exact ⟨⟨run, native, data.trans (congrArg Crypto.Ed25519.PublicKey.encode point)⟩⟩

end Crypto.Ed25519.PublicKey.RISCV64
