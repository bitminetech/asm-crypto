import Proofs.BlsHashToG2Point.Room
import Proofs.BlsFpFromBytes64.X86Invocation

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 660000

namespace Crypto.BlsHashToG2Point.X86_64.Convert

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpFromBytes64 (radixSquared radixCubed)
open Crypto.BlsFpFromBytes64.X86_64

structure Setup (l : Layout) (k : Fin 4) (profile : Profile) (auth : Authority) (base : BitVec 64) (s : Cpu) : Prop where
  room : Room l (s.regs.get .rsp) 264
  src : input s = l.area (.chunk k)
  dst : output s = l.area (.limb k)
  workCode : ∀ i, l.work.Disjoint (imageRegion profile base i)
  workTable : ∀ i, l.work.Disjoint (tableRegion base i profile)
  stackCode : ∀ i, (stack s).Disjoint (imageRegion profile base i)
  stackTable : ∀ i, (stack s).Disjoint (tableRegion base i profile)
  workRead : CanRead l.work auth
  workWrite : CanWrite l.work auth
  stackRead : CanRead (stack s) auth
  stackWrite : CanWrite (stack s) auth
  linkRead : CanRead (link s) auth
  linkValid : (link s).Valid
  stackLink : (stack s).Disjoint (link s)
  linkApart : l.work.Disjoint (link s)
  pc : s.rip = base
  live : s.ms = none
  loaded : ∀ (i : BlsFpFromBytes64.X86_64.Image), Crypto.X86_64.FieldReplay.loaded (i.bytes profile) (i.address base) s
  imageRights : ∀ i p, (imageRegion profile base i).Contains p →
    canonical p = true ∧ auth.executable p
  codeValid : ∀ i, (imageRegion profile base i).Valid
  tableValid : ∀ t, (tableRegion base t profile).Valid
  readTable : ∀ t, CanRead (tableRegion base t profile) auth
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (s.mem.readSize .q (link s).base) = true
  mulModulus : readWords (byteView s.mem) (tableRegion base .mulModulus profile).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : s.mem.readSize .q ((tableRegion base .mulModulus profile).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addModulus : readWords (byteView s.mem) (tableRegion base .addModulus).base = Crypto.BlsFpNeg.modulusWords
  squaredValue : (readWords (byteView s.mem) (tableRegion base .radixSquared).base).value = radixSquared
  cubedValue : (readWords (byteView s.mem) (tableRegion base .radixCubed).base).value = radixCubed

variable {l : Layout} {k : Fin 4} {profile : Profile} {auth : Authority} {base : BitVec 64} {s : Cpu}

def caller (h : Setup l k profile auth base s) : Caller profile base where
  cpu := s
  inputValid := by rw [h.src]; exact h.room.valid.area _
  outputValid := by rw [h.dst]; exact h.room.valid.area _
  stackValid := h.room.stack
  stackInput := by rw [h.src]; exact h.room.area _
  stackOutput := by rw [h.dst]; exact h.room.area _
  outputInput := by rw [h.dst,h.src]; exact h.room.valid.field_input k k
  stackCode := h.stackCode
  stackTable := h.stackTable
  outputCode := by rw [h.dst]; exact fun i => h.room.valid.area_outside (h.workCode i) _
  outputTable := by rw [h.dst]; exact fun i => h.room.valid.area_outside (h.workTable i) _
  outputAligned := by rw [h.dst]; exact h.room.valid.aligned _
  authority := auth
  linkValid := h.linkValid
  stackLink := h.stackLink
  outputLink := by rw [h.dst]; exact h.room.valid.area_outside h.linkApart _
  readInput := by rw [h.src]; exact fun q hit => h.workRead q (h.room.valid.inside _ _ hit)
  readOutput := by rw [h.dst]; exact fun q hit => h.workRead q (h.room.valid.inside _ _ hit)
  readStack := h.stackRead
  readLink := h.linkRead
  writeStack := h.stackWrite
  writeOutput := by rw [h.dst]; exact fun q hit => h.workWrite q (h.room.valid.inside _ _ hit)
  pc := h.pc
  live := h.live
  loaded := h.loaded
  imageRights := h.imageRights
  codeValid := h.codeValid
  tableValid := h.tableValid
  readTable := h.readTable
  stackAligned := h.stackAligned
  returnCanonical := h.returnCanonical
  mulModulus := h.mulModulus
  mulInverse := h.mulInverse
  addModulus := h.addModulus
  squaredValue := h.squaredValue
  cubedValue := h.cubedValue

theorem addresses (h : Setup l k profile auth base s) :
    (input (caller h).cpu).base = l.addr (.chunk k) ∧ (output (caller h).cpu).base = l.addr (.limb k) := by
  change (input s).base = _ ∧ (output s).base = _
  rw [h.src,h.dst]
  exact ⟨rfl,rfl⟩

#print axioms addresses

end Crypto.BlsHashToG2Point.X86_64.Convert
