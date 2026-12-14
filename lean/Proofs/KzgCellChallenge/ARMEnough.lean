import Proofs.KzgCellChallenge.ARMEntry
import Proofs.KzgCellChallenge.ARMChildTrace
import Proofs.KzgChallenge.ARMDigestView

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.CellChallenge.ARM64.Qualified

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_read8)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.Challenge.ARM64.Digest (readLimbs_view)

def regions (image : Image) (base : Word) (s : State) :=
  codeRegions image (base + 64#64) (s.readReg64 .x1 + 8#64)

def entryScope (image : Image) {base : Word} (a : Entry base) : BorrowScope :=
  scope a.request (regions image base a.cpu) (a.cpu.readReg64 .x2) (a.cpu.readReg64 .x1 + 8#64) (frame a.cpu)

structure Enough (image : Image) (base : Word) extends Entry base where
  sufficient : toEntry.need ≤ extent
  stackAvailable : 512 ≤ cpu.sp.toNat
  front : Front image toEntry (entryScope image toEntry)
  geometry : Geometry args request (regions image base cpu) (cpu.readReg64 .x2)
    (cpu.readReg64 .x1 + 8#64) (frame cpu)
  readable : ∀ p, (entryScope image toEntry).protected p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (entryScope image toEntry).exclusive p → cpu.mem.canWrite p 1 = true
  load : ∀ r, (programs image base r).CodeLoaded cpu.mem
  codeHeld : ∀ r, ∀ i < (programs image base r).code.length,
    (entryScope image toEntry).protected ((programs image base r).base + BitVec.ofNat 64 i)
  literalLow : cpu.mem.read64 (domainRegion (base + 64#64)).base = domainLow
  literalHigh : cpu.mem.read64 ((domainRegion (base + 64#64)).base + 8#64) = domainHigh
  radix : (readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.radixRegion (digestBase image (base + 64#64))).base).value =
    Crypto.Kzg.FrFromDigest.radixSquared
  modulus : readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.constantsRegion (digestBase image (base + 64#64))).base =
    Crypto.Kzg.FrSub.modulusWords
  inverse : cpu.mem.read64 ((Crypto.Kzg.FrFromDigest.ARM64.constantsRegion (digestBase image (base + 64#64))).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

variable {base : Word} {image : Image}

abbrev Enough.held (c : Enough image base) := entryScope image c.toEntry
noncomputable abbrev Enough.start (c : Enough image base) := c.toEntry.small c.held

theorem Enough.passed (c : Enough image base) : framed (normalized c.start) = checked c.start := by
  apply normalized_check _ c.front.grants
  rw [Entry.threshold, Entry.capacity]; exact c.sufficient

theorem Enough.regs (c : Enough image base) :
    (normalized c.start).readReg64 .x0 = c.cpu.readReg64 .x2 ∧
    (normalized c.start).readReg64 .x1 = c.request.base ∧
    (normalized c.start).readReg64 .x2 = c.cpu.readReg64 .x1 + 8#64 ∧
    (normalized c.start).readReg64 .lr = c.cpu.readReg64 .lr ∧
    (normalized c.start).status = .Running := by
  have h := after_check _ c.front.grants
  exact ⟨h.2.1, h.2.2.1.trans c.requestAddress, h.2.2.2.1,
    (normalized_regs c.start).regs 30#5 (by decide), h.2.2.2.2.2.2.trans c.running⟩

theorem Enough.scope_eq (c : Enough image base) :
    let s := normalized c.start
    scope c.request (codeRegions image (base + 64#64) (s.readReg64 .x2))
      (s.readReg64 .x0) (s.readReg64 .x2) (frame s) = c.held := by
  dsimp only
  rw [c.regs.1, c.regs.2.2.1]
  rfl

noncomputable def Enough.body (c : Enough image base) : Invocation image (base + 64#64) where
  cpu := normalized c.start
  args := c.args
  request := c.request
  requestAddress := c.regs.2.1
  encoded := by
    change EncodedRequest (restrictMem c.held c.cpu.mem) _ _
    have h := c.encoded
    exact ⟨fun i => (restricted_read64 _ _ _).trans (h.header i),
      fun i => (restricted_read64 _ _ _).trans (h.pointers i),
      fun i j => (restricted_read8 _ _ _).trans (h.commitment i j),
      fun i => (restricted_read64 _ _ _).trans (h.commitmentIndex i),
      fun i => (restricted_read64 _ _ _).trans (h.cellIndex i),
      fun i j => (restricted_read8 _ _ _).trans (h.cell i j),
      fun i j => (restricted_read8 _ _ _).trans (h.proof i j)⟩
  pc := congrArg (· + 64#64) c.pc
  baseAligned := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
    change (base.toNat + 64) % 16 = 0
    have := c.baseAligned; omega
  running := c.regs.2.2.2.2
  stackAligned := c.stackAligned
  stackAvailable := c.stackAvailable
  returnAligned := by rw [c.regs.2.2.2.1]; exact c.returnAligned
  geometry := by rw [c.regs.1, c.regs.2.2.1]; exact c.geometry
  readable := by
    rw [c.scope_eq]
    exact fun p h => restrict_byte_read h (c.readable p h)
  writable := by
    rw [c.scope_eq]
    exact fun p h => restrict_byte_write h (c.writable p h)
  permissions := by rw [c.scope_eq]; exact view_scoped _ _
  load := fun r => code_view (c.load r) (c.codeHeld r)
  literalLow := (restricted_read64 _ _ _).trans c.literalLow
  literalHigh := (restricted_read64 _ _ _).trans c.literalHigh
  radix := by change (readLimbs (restrictMem _ c.cpu.mem) _).value = _; rw [readLimbs_view]; exact c.radix
  modulus := by change readLimbs (restrictMem _ c.cpu.mem) _ = _; rw [readLimbs_view]; exact c.modulus
  inverse := (restricted_read64 _ _ _).trans c.inverse

theorem Enough.borrow (c : Enough image base) : c.body.scope = c.held := c.scope_eq

theorem Public.enough {a b : Enough image base} (h : Public a.toEntry b.toEntry) :
    SamePublic a.body b.body :=
  ⟨h.stack, a.regs.2.2.2.1.trans (h.link.trans b.regs.2.2.2.1.symm),
    a.regs.1.trans (h.result.trans b.regs.1.symm),
    a.regs.2.2.1.trans ((congrArg (· + 8#64) h.scratch).trans b.regs.2.2.1.symm),
    h.request, h.commitments, h.entries, h.table, h.pointers, h.commitmentIndices,
    h.cellIndices, h.cells, h.proofs⟩

#print axioms Enough.body
#print axioms Public.enough
end Crypto.Kzg.CellChallenge.ARM64.Qualified
