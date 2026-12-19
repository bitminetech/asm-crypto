import Proofs.BlsSign.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte platformState Environment byteView ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Included Permits)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsHashToG2Point.X86_64 (Grant)

variable {base top : Val} {auth : Authority} {l : Layout} {sc : BorrowScope} {c : Context}
  {s t u v a : Cpu} {e f : List Event} {g : Grant l.child c top}
  {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}


open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsHashToG2Point.X86_64.Stages (Policy)


section
local instance : BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩
open Crypto.BlsG2Compress.X86_64 (Caller clip affineCall affineTrace affine_prefix family leaves LeafImage)

theorem Base.CompressRun.realize {d : Caller (compressBase hasADX base)}
    (speed : hasADX = false) (eq : d.authority = auth) (h : Base.CompressRun d e t)
    (rights : ScopedAuthority sc auth) : Realized base c auth sc d.cpu e t := by
  subst auth
  obtain ⟨mid,core,rest,serial,rfl⟩ := h.path
  let w := clip d
  have parent : ScopedAuthority sc w.authority :=
    ⟨fun p h => rights.read p h.1,fun p h => rights.write p h.1,fun p h => rights.exec p h.1⟩
  have nested : ScopedAuthority sc (affineCall w).authority :=
    ⟨fun p h => parent.read p h.1,fun p h => parent.write p h.1,fun p h => parent.exec p h.1⟩
  have held : BlsG2Affine.X86_64.ImageBorrow (affineCall w).cpu sc :=
    ⟨fun i j hj => nested.exec _ (((affineCall w).codeRights i).code j hj).2⟩
  have text (i : LeafImage) (j : Nat) (hj : j < byteLength ((leaves (compressBase hasADX base)).bytes i)) :
      sc.protected ((leaves (compressBase hasADX base)).address i + BitVec.ofNat 64 j) := by
    cases i with
    | wrapper => exact parent.exec _ ((w.codeRights .wrapper).code j hj).2
    | toBytes i => exact parent.exec _ ((w.codeRights (.toBytes i)).code j hj).2
    | signBit i => exact parent.exec _ ((w.codeRights (.sign i)).code j hj).2
  have pre : LinkedReplay (family (compressBase hasADX base)) w.authority w.cpu
      (affineTrace (compressBase hasADX base) d.cpu) (affineCall w).cpu := affine_prefix w
  refine ⟨?_,?_⟩
  · intro r hit
    rcases List.mem_append.mp hit with h | h
    · exact (List.mem_append.mp h).elim (pre.borrowed_accesses parent r) (serial.affine.rights nested r)
    · exact serial.leaf.borrowed_accesses parent r h
  · intro env tick m same
    obtain ⟨m₁,first,x⟩ := pre.scheduled env parent
      (fun _ j hj => parent.exec _ ((w.codeRights .wrapper).code j hj).2) tick m same
    obtain ⟨m₂,second,y⟩ := serial.affine.scheduled env nested held
      (tick+(affineTrace (compressBase hasADX base) d.cpu).length) m₁ x
    obtain ⟨m₃,last,z⟩ := serial.leaf.scheduled env parent text
      (tick+(affineTrace (compressBase hasADX base) d.cpu).length+core.length) m₂ y
    exact ⟨m₃,.regular speed d rfl first second last,z⟩
end

section
local instance : BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩
open Crypto.BlsG2Compress.X86_64.ADX (Caller clip affineCall affineTrace affine_prefix family leaves LeafImage)

theorem Fast.CompressRun.realize {d : Caller (compressBase hasADX base)}
    (speed : hasADX = true) (eq : d.authority = auth) (h : Fast.CompressRun d e t)
    (rights : ScopedAuthority sc auth) : Realized base c auth sc d.cpu e t := by
  subst auth
  obtain ⟨mid,core,rest,serial,rfl⟩ := h.path
  let w := clip d
  have parent : ScopedAuthority sc w.authority :=
    ⟨fun p h => rights.read p h.1,fun p h => rights.write p h.1,fun p h => rights.exec p h.1⟩
  have nested : ScopedAuthority sc (affineCall w).authority :=
    ⟨fun p h => parent.read p h.1,fun p h => parent.write p h.1,fun p h => parent.exec p h.1⟩
  have held : BlsG2Affine.X86_64.ImageBorrow (affineCall w).cpu sc :=
    ⟨fun i j hj => nested.exec _ (((affineCall w).codeRights i).code j hj).2⟩
  have text (i : LeafImage) (j : Nat) (hj : j < byteLength ((leaves (compressBase hasADX base)).bytes i)) :
      sc.protected ((leaves (compressBase hasADX base)).address i + BitVec.ofNat 64 j) := by
    cases i with
    | wrapper => exact parent.exec _ ((w.codeRights .wrapper).code j hj).2
    | toBytes i => exact parent.exec _ ((w.codeRights (.toBytes i)).code j hj).2
    | signBit i => exact parent.exec _ ((w.codeRights (.sign i)).code j hj).2
  have pre : LinkedReplay (family (compressBase hasADX base)) w.authority w.cpu
      (affineTrace (compressBase hasADX base) d.cpu) (affineCall w).cpu := affine_prefix w
  refine ⟨?_,?_⟩
  · intro r hit
    rcases List.mem_append.mp hit with h | h
    · exact (List.mem_append.mp h).elim (pre.borrowed_accesses parent r) (serial.affine.rights nested r)
    · exact serial.leaf.borrowed_accesses parent r h
  · intro env tick m same
    obtain ⟨m₁,first,x⟩ := pre.scheduled env parent
      (fun _ j hj => parent.exec _ ((w.codeRights .wrapper).code j hj).2) tick m same
    obtain ⟨m₂,second,y⟩ := serial.affine.scheduled env nested held
      (tick+(affineTrace (compressBase hasADX base) d.cpu).length) m₁ x
    obtain ⟨m₃,last,z⟩ := serial.leaf.scheduled env parent text
      (tick+(affineTrace (compressBase hasADX base) d.cpu).length+core.length) m₂ y
    exact ⟨m₃,.adx speed d rfl first second last,z⟩
end

theorem EncRun.realize {fast : Bool} (h : EncRun fast (compressBase hasADX base) auth s e t)
    (speed : hasADX = fast) (rights : ScopedAuthority sc auth) : Realized base c auth sc s e t := by
  cases h with
  | regular d eq path => exact Base.CompressRun.realize speed eq path rights
  | adx d eq path => exact Fast.CompressRun.realize speed eq path rights

theorem EncHop.realize (h : EncHop base auth s e t) (p : Entry l msg dst base hasADX auth a)
    (rights : ScopedAuthority sc auth) : Realized base c auth sc s e t := by
  cases h with
  | run front child => exact (Realized.wrapper p rights front).append (child.realize rfl rights)

theorem Serial.realize (h : Serial base auth g msg dst a e s)
    (p : Initial l msg dst base auth g a)
    (k : Policy l.child (workerBase base) auth sc)
    (inc : Included c.sc sc) (witness : Environment sc) : Realized base c auth sc a e s := by
  have r := k.rights
  cases h with
  | early start _ path =>
    exact (start.realize p.front r).append (Realized.wrapper p.entry r path)
  | stop start _ _ _ hash _ path =>
    exact ((start.realize p.front r).append (hash.realize p.entry k inc witness)).append
      (Realized.wrapper p.entry r path)
  | success start _ _ _ hash _ branch _ mul _ enc _ release =>
    have first := (start.realize p.front r).append (hash.realize p.entry k inc witness)
    have second := (first.append (Realized.wrapper p.entry r branch)).append (mul.realize p.entry r)
    exact (second.append (enc.realize p.entry r)).append (Realized.wrapper p.entry r release)

#print axioms Base.CompressRun.realize
#print axioms Fast.CompressRun.realize
#print axioms EncRun.realize
#print axioms EncHop.realize
#print axioms Serial.realize

end Crypto.BlsSign.X86_64.Stages
