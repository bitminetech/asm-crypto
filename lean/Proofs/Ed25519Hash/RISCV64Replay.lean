import Proofs.Ed25519PublicKey.RISCV64SharedText
import Proofs.Ed25519Hash.RISCV64Wrapper

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp BorrowedSailTrace
  decodeNative nativeInstruction)
open Crypto.Keccak256 (byteLength CodeLoaded)

open Crypto.Poly1305.RISCV64 (Op decodeChunk execute checkFragment dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode segmentFromLoadedText)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Baseline (BorrowScope)

private def liftPoly (op : Op) : NativeOp := .core (.core (.core op))

private theorem projectPoly {decoded : Nat × LeanRV64D.instruction} {op : Op}
    (native : nativeInstruction decoded = some (liftPoly op)) :
    polyInstruction decoded = some op := by
  unfold nativeInstruction at native
  split at native
  · simp [liftPoly] at native
  · unfold Crypto.X25519.Invert.RISCV64.instruction at native
    split at native
    · rename_i found h
      have same := Option.some.inj native
      cases same
      exact h
    · rename_i absent
      unfold Crypto.X25519.Invert.RISCV64.callerInstruction at native
      split at native
      · simp [liftPoly] at native
      · unfold aesInstruction at native
        split at native <;> simp_all [liftPoly]

private theorem sliceCertificate (start count : Nat) (m : Machine) (profile : DecodeProfile m)
    (n : Nat) (inside : n < ((unixImage.drop start).take count).length)
    (compatible : ∀ j < ((unixImage.drop start).take count).length,
      decodeNative ((unixImage.drop start).take count)[j]! =
        (decodeChunk ((unixImage.drop start).take count)[j]!).map liftPoly) :
    ChunkImageDecodeAt polyInstruction decodeChunk ((unixImage.drop start).take count) m n := by
  have within : start + n < unixImage.length := by
    simp only [List.length_take, List.length_drop] at inside
    omega
  have same : ((unixImage.drop start).take count)[n]! = unixImage[(start + n)]! := by
    rw [getElem!_pos ((unixImage.drop start).take count) n inside, getElem!_pos unixImage (start + n) within, List.getElem_take, List.getElem_drop]
  obtain ⟨width, ast, native, decoded, projection, reader⟩ :=
    sail_decode m profile (start + n) within
  rw [← same, compatible n inside] at reader
  rw [← same] at decoded
  cases localDecode : decodeChunk ((unixImage.drop start).take count)[n]! with
  | none => simp only [localDecode, Option.map_none, reduceCtorEq] at reader
  | some op =>
    simp only [localDecode, Option.map_some, Option.some.injEq] at reader
    subst native
    exact ⟨width, ast, op, decoded, projectPoly projection, localDecode⟩

theorem linkedSegment {s : CPU} {base : Addr} {scope : BorrowScope}
    (start count : Nat) (code : List Op)
    (position : s.pc = base + BitVec.ofNat 64 (byteLength (unixImage.take start)))
    (aligned : s.pc.toNat % 2 = 0)
    (place : ChunkCodePlacement unixImage base s.mem)
    (loaded : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) base unixImage)
    (rights : ScopedPermissions scope s.mem)
    (dataGrants : ∀ access ∈ dataEvents code s, access.permitted s.mem = true)
    (dataRAM : ∀ access ∈ dataEvents code s, RAMWindow access.span.1 access.span.2)
    (checked : checkFragment ((unixImage.drop start).take count) 0 code = true)
    (valid : (((unixImage.drop start).take count).all fun bytes =>
      (decodeChunk bytes).any validPoly) = true)
    (compatible : (((unixImage.drop start).take count).all fun bytes =>
      decide (decodeNative bytes = (decodeChunk bytes).map liftPoly)) = true) :
    BorrowedSailTrace scope.protected s (observePolyCode code s) (execute code s) := by
  let leading := unixImage.take start
  let image := (unixImage.drop start).take count
  let trailing := (unixImage.drop start).drop count
  have partition : leading ++ image ++ trailing = unixImage := by
    simp only [leading, image, trailing, List.append_assoc, List.take_append_drop]
  have fits : byteLength leading + byteLength image + 2 ≤ byteLength unixImage + 2 := by
    rw [← partition]
    simp only [byteLength, List.flatMap_append, List.length_append]
    omega
  have shape : ∀ parcel ∈ image, ChunkPacked parcel := by
    intro parcel seen
    apply place.packed parcel
    rw [← partition]
    exact List.mem_append_left _ (List.mem_append_right _ seen)
  have segment := segmentFromLoadedText base leading image trailing code position aligned
    (partition ▸ loaded) _ place.window place.executable fits shape dataGrants dataRAM
  apply Crypto.Ed25519.PublicKey.RISCV64.borrowedSegment_observed segment checked valid _ rights
  intro machine index profile inside
  apply sliceCertificate start count machine profile index inside
  intro j bound
  have member : image[j]! ∈ image := by
    rw [getElem!_pos image j bound]
    exact List.getElem_mem bound
  exact of_decide_eq_true (List.all_eq_true.mp compatible _ member)

open Crypto.Ed25519.PublicKey.RISCV64 (forwardEven)
open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave)

inductive WrapperPhase where
  | enter | header | copy | init | prefix | message | final | leave

def WrapperPhase.start : WrapperPhase → Nat
  | .enter => 0 | .header => 14 | .copy => 23 | .init => 29
  | .prefix => 31 | .message => 34 | .final => 37 | .leave => 40

def WrapperPhase.count : WrapperPhase → Nat
  | .enter => 14 | .header => 9 | .copy => 6 | .init => 2
  | .prefix | .message | .final => 3 | .leave => 15

def WrapperPhase.offset : WrapperPhase → Nat
  | .enter => 0 | .header => 28 | .copy => 48 | .init => 64
  | .prefix => 70 | .message => 78 | .final => 86 | .leave => 94

def WrapperPhase.program : WrapperPhase → List Op
  | .enter => callerEnter 304
  | .header => wrapperHeader
  | .copy => copyBody
  | .init => initArgs ++ [.core (.core (.jal 1 (shaBaseOffset + 96#64 - 66#64)))]
  | .prefix => prefixArgs ++ [.core (.core (.jal 1 (shaBaseOffset + 176#64 - 74#64)))]
  | .message => messageArgs ++ [.core (.core (.jal 1 (shaBaseOffset + 176#64 - 82#64)))]
  | .final => finalArgs ++ [.core (.core (.jal 1 (shaBaseOffset + 464#64 - 90#64)))]
  | .leave => callerLeave 304

structure WrapperText (base : Addr) (s : CPU) : Prop where
  placement : ChunkCodePlacement unixImage base s.mem
  loaded : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) base unixImage
  even : base.toNat % 2 = 0

set_option maxRecDepth 8192 in
theorem wrapperPhase {base : Addr} {s : CPU} {scope : BorrowScope}
    (phase : WrapperPhase) (text : WrapperText base s)
    (position : s.pc = base + BitVec.ofNat 64 phase.offset)
    (rights : ScopedPermissions scope s.mem)
    (dataGrants : ∀ access ∈ dataEvents phase.program s, access.permitted s.mem = true)
    (dataRAM : ∀ access ∈ dataEvents phase.program s, RAMWindow access.span.1 access.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode phase.program s) (execute phase.program s) := by
  have offset : byteLength (unixImage.take phase.start) = phase.offset := by
    cases phase <;> decide +kernel
  have aligned : s.pc.toNat % 2 = 0 := by
    rw [position]
    exact forwardEven base phase.offset text.even (by cases phase <;> decide)
  apply linkedSegment phase.start phase.count phase.program (by rw [offset]; exact position)
    aligned text.placement text.loaded rights dataGrants dataRAM
  all_goals cases phase <;> decide +kernel

inductive HashChild where
  | init | prefix | message | final

def HashChild.phase : HashChild → WrapperPhase
  | .init => .init | .prefix => .prefix | .message => .message | .final => .final

def HashChild.target : HashChild → BitVec 64
  | .init => shaBaseOffset + 96#64
  | .prefix | .message => shaBaseOffset + 176#64
  | .final => shaBaseOffset + 464#64

def HashChild.continuation : HashChild → Nat
  | .init => 70 | .prefix => 78 | .message => 86 | .final => 94

def HashChild.argument (k : HashChild) (s : CPU) : BitVec 64 :=
  match k with
  | .init => s.reg 11#5
  | .prefix => s.reg 2#5 + 208#64
  | .message => s.reg 9#5
  | .final => s.reg 8#5

structure Handoff (k : HashChild) (base : Addr) (s out : CPU) : Prop where
  pc : out.pc = base + k.target
  link : out.reg 1#5 = base + BitVec.ofNat 64 k.continuation
  context : out.reg 10#5 = s.reg 2#5
  argument : out.reg 11#5 = k.argument s
  memory : out.mem = s.mem
  saved : ∀ r, r ≠ 1#5 → r ≠ 10#5 → r ≠ 11#5 → out.reg r = s.reg r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem handoff (k : HashChild) (base : Addr) (s : CPU)
    (entry : s.pc = base + BitVec.ofNat 64 k.phase.offset) :
    Handoff k base s (execute k.phase.program s) := by
  cases k <;> constructor <;>
    simp (config := {decide := true}) [HashChild.phase, HashChild.target, HashChild.continuation,
      HashChild.argument, WrapperPhase.program, WrapperPhase.offset, initArgs, prefixArgs, messageArgs,
      finalArgs, shaBaseOffset, execute, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.put, CPU.advance, CPU.reg, entry, BitVec.add_assoc]
  all_goals
    intro r h1 h10 h11
    have diff (i : BitVec 5) (h : r ≠ i) : r.toNat ≠ i.toNat := fun same =>
      h (BitVec.eq_of_toNat_eq same)
    have n1 : r.toNat ≠ 1 := diff 1#5 h1
    have n10 : r.toNat ≠ 10 := diff 10#5 h10
    have n11 : r.toNat ≠ 11 := diff 11#5 h11
    simp [Ne.symm n1, Ne.symm n10, Ne.symm n11]

private theorem handoffNoData (k : HashChild) (s : CPU) : dataEvents k.phase.program s = [] := by
  cases k <;> rfl

theorem linkedHandoff {base : Addr} {s : CPU} {scope : BorrowScope} (k : HashChild)
    (text : WrapperText base s) (entry : s.pc = base + BitVec.ofNat 64 k.phase.offset)
    (rights : ScopedPermissions scope s.mem) :
    let out := execute k.phase.program s
    Handoff k base s out ∧
      BorrowedSailTrace scope.protected s (observePolyCode k.phase.program s) out := by
  refine ⟨handoff k base s entry, wrapperPhase k.phase text entry rights ?_ ?_⟩
  all_goals intro a observed; rw [handoffNoData] at observed; cases observed

end Crypto.Ed25519.Hash.RISCV64
