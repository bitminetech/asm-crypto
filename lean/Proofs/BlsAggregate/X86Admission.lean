import Proofs.BlsAggregate.X86Grants
import Proofs.BlsAggregate.X86AdditionImage
import Proofs.BlsAggregate.X86ParserImage
import Proofs.BlsAggregate.X86NormalCompression
import Proofs.BlsAggregate.X86FastCompression

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView DataByte)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

variable [FeatureProfile]

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Mul.Standard.X86_64 (clippedAuthority clipped_subset clipped_scoped)

def codeAt (base x : Val) :=
  (Region.mk base (byteLength instructions)).Contains x ∨
  BlsG2Uncompress.X86_64.linkedCode hasADX (Child.parse.receiver base) x ∨
  (∃ s : Cpu, s.rip = Child.add.receiver base ∧ ∃ j, (BlsG2Add.X86_64.imageRegion s j).Contains x) ∨
  (hasADX = false ∧ ∃ s, BlsG2Compress.X86_64.imageMember (Child.compress.receiver base) s x) ∨
  (hasADX = true ∧ ∃ s, BlsG2Compress.X86_64.ADX.imageMember (Child.compress.receiver base) s x)

def pools (base x : Val) :=
  (oneLiteral base).Contains x ∨
  (∃ s, BlsG2Uncompress.X86_64.linkedLiteral hasADX (Child.parse.receiver base) s x) ∨
  (∃ j, (BlsG2Add.X86_64.arithmeticPool (Child.add.receiver base) j).Contains x) ∨
  (BlsG2Add.X86_64.oneRegion (Child.add.receiver base)).Contains x ∨
  (hasADX = false ∧ ∃ s, BlsG2Compress.X86_64.constantsMember (Child.compress.receiver base) s x) ∨
  (hasADX = true ∧ ∃ s, BlsG2Compress.X86_64.ADX.constantsMember (Child.compress.receiver base) s x)

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared x := codeAt base x ∨ pools base x ∨ (header s).region.Contains x ∨ (linkArea s).Contains x
  exclusive x := (layoutAt s).area.Contains x ∨ (output s).Contains x

def authority (base : Val) (s : Cpu) (a : Authority) := clippedAuthority a (scopeAt base s) (codeAt base)

structure Entry (o : Cpu) (a : Authority) : Prop extends Access o a where
  parser : ParserImage hasADX (Child.parse.receiver o.rip) o a
  addition : AdditionImage (Child.add.receiver o.rip) o a
  normalImage : hasADX = false → Normal.CompressionImage (Child.compress.receiver o.rip) o a
  fastImage : hasADX = true → Fast.CompressionImage (Child.compress.receiver o.rip) o a

variable {o : Cpu} {a : Authority}

theorem Entry.resources (h : Entry o a) : Resources o a where
  placed := h.placed
  auth := h.auth
  code := fun stable => h.freeze (fun p off _ =>
    (stable.outside h.placed.good p off).trans ((saved_frame o h.placed.good).outside h.placed.good p off))
  target := h.target
  reject := (h.auth.code 433 (by decide +kernel)).1
  repeatPC := (h.auth.code 354 (by decide +kernel)).1
  push := fun stack p hit => h.stackWrite p (h.placed.good.child_inside p (push_inside h.placed stack p hit))
  parse := fun lt r => h.parse h.parser lt r
  add := fun r => h.add h.addition r
  finish := (h.auth.code 438 (by decide +kernel)).1
  encodedCode := fun r => h.encoded r
  normal := fun eq {_ _} r => Normal.encoding h.toAccess (h.normalImage eq) r
  accelerated := fun eq {_ _} r => Fast.encoding h.toAccess (h.fastImage eq) r
  final := h.final
  live := h.live
  empty := (h.auth.code 426 (by decide +kernel)).1
  ownCode := h.code
  grants := capture_grants o a h.live (saved_valid h.placed) (fun p hit => h.stackWrite p (h.savedInside p hit))
    (h.headerWord 8 (by decide)) (h.headerWord 16 (by decide))
  setupRights := h.initRights
  pool := h.pool

structure Call (base : Val) where
  cpu : Cpu
  outer : Authority
  pc : cpu.rip = base
  separate : ∀ p, (scopeAt base cpu).exclusive p → ¬(scopeAt base cpu).shared p
  invocation : Entry cpu (authority base cpu outer)

def Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (scopeAt base c.cpu)

theorem Call.rights {base : Val} (c : Call base) :
    ScopedAuthority (scopeAt base c.cpu) (authority base c.cpu c.outer) :=
  clipped_scoped _ _ _ (fun _ h => .inl (.inl h))

theorem Entry.images (h : Entry o a) : Images hasADX o.rip (scopeAt o.rip o) := by
  have normal (eq : hasADX = false) (s : Cpu) (j : BlsG2Compress.X86_64.Image) (n : Nat) (fit : n < byteLength j.bytes) :
      (scopeAt o.rip o).protected (j.address (Child.compress.receiver o.rip) s + BitVec.ofNat 64 n) :=
    .inl (.inl (.inr (.inr (.inr (.inl ⟨eq,s,j,caller_region_contains_offset _ ((h.normalImage eq).valid s j) n fit⟩)))))
  have fast (eq : hasADX = true) (s : Cpu) (j : BlsG2Compress.X86_64.ADX.Image) (n : Nat) (fit : n < byteLength j.bytes) :
      (scopeAt o.rip o).protected (j.address (Child.compress.receiver o.rip) s + BitVec.ofNat 64 n) :=
    .inl (.inl (.inr (.inr (.inr (.inr ⟨eq,s,j,caller_region_contains_offset _ ((h.fastImage eq).valid s j) n fit⟩)))))

  constructor
  · intro _ n fit
    exact .inl (.inl (.inl (caller_region_contains_offset _ h.valid n fit)))
  · intro j n fit
    exact .inl (.inl (.inr (.inl (.inl ⟨j,caller_region_contains_offset _ (h.parser.valid j) n fit⟩))))
  · intro s pc
    exact ⟨fun j n fit => .inl (.inl (.inr (.inr (.inl ⟨s,pc,j,
      caller_region_contains_offset _ (h.addition.codeValid s pc j) n fit⟩))))⟩
  · intro eq _ n fit
    exact normal eq o .wrapper n fit
  · intro eq j n fit
    cases j with
    | wrapper => exact normal eq o .wrapper n fit
    | toBytes i => exact normal eq o (.toBytes i) n fit
    | signBit i => exact normal eq o (.sign i) n fit
  · intro eq s pc
    letI : BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩
    refine ⟨fun j n fit => ?_⟩
    have anchor : BlsG2Compress.X86_64.affineAnchor (Child.compress.receiver o.rip) s = s := by
      rw [BlsG2Compress.X86_64.affineAnchor,← pc]
    have held := normal eq s (.affine j) n fit
    rw [BlsG2Compress.X86_64.Image.address,anchor] at held
    exact held
  · intro eq _ n fit
    exact fast eq o .wrapper n fit
  · intro eq j n fit
    cases j with
    | wrapper => exact fast eq o .wrapper n fit
    | toBytes i => exact fast eq o (.toBytes i) n fit
    | signBit i => exact fast eq o (.sign i) n fit
  · intro eq s pc
    letI : BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩
    refine ⟨fun j n fit => ?_⟩
    have anchor : BlsG2Compress.X86_64.ADX.affineAnchor (Child.compress.receiver o.rip) s = s := by
      rw [BlsG2Compress.X86_64.ADX.affineAnchor,← pc]
    have held := fast eq s (.affine j) n fit
    rw [BlsG2Compress.X86_64.ADX.Image.address,anchor] at held
    exact held

#print axioms Entry.resources
#print axioms Call.rights
#print axioms Entry.images

end Crypto.BlsAggregate.X86_64
