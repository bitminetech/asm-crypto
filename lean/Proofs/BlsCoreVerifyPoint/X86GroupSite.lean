import Proofs.BlsG2Decode.Canonical
import Proofs.BlsCoreVerifyPoint.X86GroupLayout

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.X86_64 (loc slot flagRegion usage entrySaved childLink activeStack)

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsG2Mul.Standard.X86_64 (CanRead)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2InSubgroup (Site)
open Crypto.BlsG2InSubgroup.X86_64 (Resources scopeAt target atIndex instructions entryLink link image subgroupStatic Tables)

def groupBase (fast : Bool) (base : Val) :=
  CallSite.group.target fast base

structure GroupSite [FeatureProfile] (base : Val) (auth : Authority) (s : Cpu) : Prop where
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  flagAligned : (s.regs.get .rsi).toNat % 8 = 0
  returnCanonical : canonical (link s) = true
  targets : ∀ k, canonical (target base k) = true
  links : ∀ n : Site, canonical (atIndex base (n.val+1)) = true
  code : loaded instructions base s
  codeValid : (image base).Valid
  executeCode : ∀ i < byteLength instructions,
    canonical (base+BitVec.ofNat 64 i) = true ∧ auth.executable (base+BitVec.ofNat 64 i)
  separate : ∀ p, (scopeAt base s).exclusive p → ¬(scopeAt base s).shared p
  tables : ∀ k (t : Cpu), t.rip = target base k →
    (∀ p, subgroupStatic (target base k) t p k → t.mem.read p = s.mem.read p) →
    Tables (target base k) t auth k
  reads : ∀ i, CanRead (slot s i) auth
  readStack : CanRead (groupStack s) auth
  readLink : CanRead (entryLink s) auth
  writes : ∀ p, (scopeAt base s).exclusive p → canonical p = true ∧ auth.writable p

def group_call (p : Entry l msg dst base fast auth a) (h : Landing l msg (stack a) fast base .group s)
    (ok : Parsed l (wire l (memory a)) (memory s))
    (u : letI : FeatureProfile := ⟨fast⟩
    GroupSite (groupBase fast base) auth s) : letI : FeatureProfile := ⟨fast⟩
    Resources (groupBase fast base) := by
  letI : FeatureProfile := ⟨fast⟩
  have v := p.inputs.space
  have g := v.parse_output
  have src : s.regs.get .rdi = l.r := h.actual.1
  have dst : s.regs.get .rsi = (stack a).body := h.actual.2
  have top : 16 ≤ (stack a).own := by change _ ≤ 72;decide
  have st : groupStack s = stackRegion (stack a).child 3608 := by
    change stackRegion (s.regs.get .rsp) 3608 = _
    rw [h.sp]
  have fo : flagRegion s = flag (stack a) := by
    change Region.mk (s.regs.get .rsi) 8 = _
    rw [dst];rfl
  have cap : 3608 ≤ (stack a).depth := by change _ ≤ 3688;decide
  have room : 3608 ≤ (s.regs.get .rsp).toNat := by rw [h.sp];exact cap.trans (Stack.available v.room)
  have si : slot s .input = l.slot .signature := by
    change Region.mk (s.regs.get .rdi) 288 = _
    rw [src];rfl
  have aligned := u.flagAligned
  change (s.regs.get .rsi).toNat % 8 = 0 at aligned
  rw [dst] at aligned
  have base8 : (groupStack s).base.toNat % 8 = 0 := by
    change ((s.regs.get .rsp) - 3608#64).toNat % 8 = 0
    rw [BitVec.toNat_sub_of_le (by change 3608 ≤ (s.regs.get .rsp).toNat;exact room), h.sp]
    change ((stack a).child.toNat - 3608) % 8 = 0
    have eq : (stack a).child.toNat = (stack a).body.toNat - 8 := by
      unfold Stack.child
      rw [BitVec.toNat_sub_of_le]
      · rfl
      · change 8 ≤ (stack a).body.toNat
        have fit : 3768 ≤ (a.regs.get .rsp).toNat := v.room
        change 8 ≤ ((a.regs.get .rsp) - 72#64).toNat
        rw [BitVec.toNat_sub_of_le (by change 72 ≤ (a.regs.get .rsp).toNat;omega)]
        change 8 ≤ (a.regs.get .rsp).toNat - 72
        omega
    omega
  have geom : GroupLayout s :=
    ⟨by rw [st];exact Stack.child_valid v.room cap,by rw [si];exact g.1,
     by rw [st,si];exact v.outside cap (v.layout.inside .signature),
     by rw [src];exact g.2.1,base8⟩
  have canon : BlsG2Mul.Canonical (memory s) (loc s .input) := by
    change BlsG2Mul.Canonical _ (s.regs.get .rdi)
    rw [src]
    exact BlsG2Decode.parser_canonical ok.point rfl

  have lk : (entryLink s).Valid := by
    rw [entryLink,h.sp]
    change (stack a).returnSlot.Valid
    rw [← Stack.slice_link]
    exact regionSlice_valid _ _ _ (Stack.valid v.room) (by change 3688+8 ≤ 3768;decide)
  exact {
    cpu := s
    authority := auth
    pc := h.pc
    live := h.live
    aligned := u.aligned
    layout := geom.buffers
    available := room
    flagValid := by rw [fo];exact flag_valid v.room top
    flagAligned := u.flagAligned
    flagApart := by change (groupStack s).Disjoint (flagRegion s);rw [st,fo];exact fun p hit => Stack.child_local v.room cap p ⟨hit.1,flag_local v.room top p hit.2⟩
    inStack := geom.inside
    childApart := geom.child
    linkApart := geom.link
    savedApart := geom.saved
    linkValid := lk
    returnCanonical := u.returnCanonical
    targets := u.targets
    links := u.links
    code := u.code
    codeValid := u.codeValid
    executeCode := u.executeCode
    separate := u.separate
    tables := u.tables
    reads := u.reads
    readStack := u.readStack
    readLink := u.readLink
    writes := u.writes
    canonicalInput := canon
  }

theorem group_cpu (p : Entry l msg dst base fast auth a) (h : Landing l msg (stack a) fast base .group s)
    (ok : Parsed l (wire l (memory a)) (memory s))
    (u : letI : FeatureProfile := ⟨fast⟩
    GroupSite (groupBase fast base) auth s) : letI : FeatureProfile := ⟨fast⟩
    (group_call p h ok u).cpu = s := by
  letI : FeatureProfile := ⟨fast⟩
  rfl

#print axioms group_cpu

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
