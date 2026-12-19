import Proofs.BlsPairingCheck.Layout
import Proofs.HMACSHA256.RegionSlice
import Reference.KzgVerifyImpl

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (Within aligned_plus)

structure Layout where
  setup : Word
  area : Word
  valid : Word

def Layout.key (l : Layout) : Region := ⟨l.setup,288⟩
def Layout.state (l : Layout) : Region := ⟨l.area,5864⟩
def Layout.out (l : Layout) : Region := ⟨l.valid,8⟩
def Layout.prefix (l : Layout) : Region := ⟨l.area,352⟩
def Layout.proof (l : Layout) := l.area + 144#64
def Layout.z (l : Layout) := l.area + 288#64
def Layout.y (l : Layout) := l.area + 320#64
def Layout.scalar (l : Layout) := l.area + 352#64
def Layout.pairs (l : Layout) := l.area + 384#64
def Layout.work (l : Layout) := l.area + 1256#64
def Layout.p (l : Layout) := l.pairs + 8#64
def Layout.h (l : Layout) := l.pairs + 152#64
def Layout.copy (l : Layout) := l.pairs + 440#64
def Layout.q (l : Layout) := l.pairs + 584#64
def Layout.check (l : Layout) : BlsPairingCheck.Layout := ⟨l.pairs,l.work,l.valid,2⟩

structure Layout.Valid (l : Layout) : Prop where
  key : l.key.Valid
  state : l.state.Valid
  out : l.out.Valid
  setupAligned : l.setup.toNat % 8 = 0
  areaAligned : l.area.toNat % 8 = 0
  validAligned : l.valid.toNat % 8 = 0
  keyState : l.key.Disjoint l.state
  keyOut : l.key.Disjoint l.out
  separate : l.state.Disjoint l.out

variable {l : Layout} {stack : Region} (v : l.Valid)
include v

theorem Layout.Valid.check_in : Within l.check.input l.state :=
  regionSlice_inside _ 384 872 v.state (by change 384 + 872 ≤ 5864; decide)

theorem Layout.Valid.scratch_in : Within l.check.scratch l.state :=
  regionSlice_inside _ 1256 4608 v.state (by change 1256 + 4608 ≤ 5864; decide)

theorem Layout.Valid.pairing (hs : stack.Valid) (hw : stack.Disjoint l.state)
    (ho : stack.Disjoint l.out) : BlsPairingCheck.Frame l.check stack :=
  ⟨regionSlice_valid _ 384 872 v.state (by change 384 + 872 ≤ 5864; decide),regionSlice_valid _ 1256 4608 v.state (by change 1256 + 4608 ≤ 5864; decide),
   v.out,hs,regionSlices_disjoint _ 384 872 1256 4608 v.state (by decide) (by change 1256 + 4608 ≤ 5864; decide),
   fun p h => v.separate p ⟨v.check_in p h.1,h.2⟩,
   fun p h => v.separate p ⟨v.scratch_in p h.2,h.1⟩,
   fun p h => hw p ⟨h.1,v.check_in p h.2⟩,
   fun p h => hw p ⟨h.1,v.scratch_in p h.2⟩,
   ho,aligned_plus v.areaAligned (n := 384) (by decide),
   aligned_plus v.areaAligned (n := 1256) (by decide),v.validAligned⟩

#print axioms Layout.Valid.check_in
#print axioms Layout.Valid.scratch_in
#print axioms Layout.Valid.pairing

end Crypto.Kzg.VerifyImpl
