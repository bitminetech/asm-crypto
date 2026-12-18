import Proofs.BlsHashToG2Point.Room
import Proofs.BlsSimpleSwu.X86PairedSerial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.MapCall

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG2Uncompress.X86_64 (SquareRoom MulRoom NegRoom)
open Crypto.BlsFp6Mul (fromFp2 reduced)
open Crypto.BlsSimpleSwu (encoded_reduced)
open Crypto.BlsSimpleSwu.X86_64
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

structure Setup (l : Layout) (k : Fin 2) (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  room : Room l (s.regs.get .rsp) 2360
  src : s.regs.get .rsi = l.addr (.u k)
  dst : s.regs.get .rdi = l.addr (.xy k)
  data : l.ready (byteView s.mem) k
  table : (layout s).tableArea.Valid
  frameTable : (frame s).Disjoint (layout s).tableArea
  linkWork : (incoming s).Disjoint l.work
  writable : ∀ p, l.work.Contains p → auth.writable p
  stackWrite : ∀ p, (frame s).Contains p → auth.writable p
  image : Crypto.X86_64.FieldReplay.loaded (instructions fast) base s
  code : CodeAuthority (instructions fast) base auth
  push : LinkAccess auth (BlsSimpleSwu.X86_64.source base .squareU s)
  target : ∀ site : CallSite, X86.canonical (site.target fast base) = true
  link : ∀ site : CallSite, X86.canonical (base + BitVec.ofNat 64 (site.offset + 5)) = true
  pc : s.rip = base
  live : s.ms = none
  pushes : ∀ i < 6, ∀ p, Crypto.X86_64.DataByte
    ⟨true, s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p →
    canonical p = true ∧ auth.writable p
  scanRead : ScanReads auth (BlsSimpleSwu.X86_64.source base .denom s)
  normal : canonical (base + 285#64) = true
  constants : ∀ i : Fin 3, value s s (.coeff i) = coefficient i
  squares : ∀ op : Square, SquareRoom fast auth (slots fast base op.site s)
  products : ∀ op : Times, MulRoom fast auth (slots fast base op.site s)
  sum : AddRoom fast (CallSite.denom.target fast base) auth (slots fast base .denom s)
  skipTarget : X86.canonical (base + 427#64) = true
  inversions : ∀ op : Inversion,
    InvRoom fast (op.site.target fast base) auth (slots fast base op.site s)
  negative : ∀ op : Negation, NegRoom auth (slots fast base op.site s)
  addition : ScalarRoom (CallSite.plusOne.target fast base) auth (slots fast base .plusOne s)
  grants : ∀ point, CopyAccess point auth (BlsSimpleSwu.X86_64.source base .denom s)
  curves : ∀ b : Bool, @CurveRoom ⟨fast⟩ ((curveSite b).target fast base)
    auth (slots fast base (curveSite b) s)
  roots : ∀ b : Bool, @BlsG2Uncompress.X86_64.RootRoom ⟨fast⟩ ((rootSite b).target fast base)
    auth (slots fast base (rootSite b) s)
  statusTarget : ∀ b, X86.canonical (base + statusDestination b) = true
  signs : ∀ y : Bool, signRoom fast (CallSite.signU.target fast base) auth (slots fast base (signSite y) s)
  signReads : SignReads auth (BlsSimpleSwu.X86_64.source base .denom s)
  successPC : X86.canonical (base + 1159#64) = true
  linkValid : (incoming s).Valid
  linkFrame : (incoming s).Disjoint (frame s)
  returnPC : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  pops : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
    ⟨false, workingStack s + 888#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
    X86.canonical p = true ∧ auth.readable p

variable {l : Layout} {k : Fin 2} {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}

theorem Setup.value_eq (h : Setup l k fast base auth s) :
    BlsSimpleSwu.X86_64.parameter s = fromFp2 (l.param k) := by
  change (BlsFp6Neg.readFp2 (byteView s.mem) (s.regs.get .rsi)).values = _
  rw [h.src]
  exact h.data

theorem Setup.output_eq (h : Setup l k fast base auth s) : output s = l.area (.xy k) := by
  rw [output,h.dst]
  rfl

theorem Setup.geometry (h : Setup l k fast base auth s) : Geometry s := by
  have source : (layout s).inputArea = l.area (.u k) := by
    change (⟨s.regs.get .rsi,96⟩ : Region) = _
    rw [h.src]
    rfl
  exact ⟨h.room.available,by rw [source];exact h.room.valid.area _,h.table,
    by rw [source];exact h.room.area _,h.frameTable,by rw [h.output_eq];exact h.room.area _⟩

def invoke (h : Setup l k fast base auth s) : Finishing fast base where
  cpu := s
  authority := auth
  gate := ⟨h.geometry,h.image,h.code,h.stackWrite,h.push,h.target,h.link⟩
  canonical := by rw [h.value_eq]; exact encoded_reduced _
  outputValid := by rw [h.output_eq]; exact h.room.valid.area _
  outputWrite := by rw [h.output_eq]; exact fun p hit => h.writable p (h.room.valid.inside _ _ hit)
  linkOutput := by rw [h.output_eq]; exact h.room.valid.outside_area h.linkWork _
  pc := h.pc
  live := h.live
  pushes := h.pushes
  scanRead := h.scanRead
  normal := h.normal
  constants := h.constants
  squares := h.squares
  products := h.products
  sum := h.sum
  skipTarget := h.skipTarget
  inversions := h.inversions
  negative := h.negative
  addition := h.addition
  grants := h.grants
  curves := h.curves
  roots := h.roots
  statusTarget := h.statusTarget
  signs := h.signs
  signReads := h.signReads
  successPC := h.successPC
  linkValid := h.linkValid
  linkFrame := h.linkFrame
  returnPC := h.returnPC
  pops := h.pops

theorem same {t : Cpu} {auth' : Authority} (a : Setup l k fast base auth s)
    (b : Setup l k fast base auth' t) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    SamePublic (invoke a).cpu (invoke b).cpu :=
  ⟨a.pc.trans b.pc.symm,stack,a.src.trans b.src.symm,a.dst.trans b.dst.symm,link,
    a.value_eq.trans b.value_eq.symm⟩

#print axioms Setup.value_eq
#print axioms Setup.output_eq
#print axioms Setup.geometry
#print axioms same

end Crypto.BlsHashToG2Point.X86_64.MapCall
