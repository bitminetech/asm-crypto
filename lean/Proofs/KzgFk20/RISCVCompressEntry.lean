import Proofs.KzgBlobToKzgCommitment.RISCVCompression
import Proofs.KzgFk20.RISCVReversalRun
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.RISCV64.SailPort (RAMWindow)

abbrev compressBase (w : Session) := receiver w.base .compress

structure CompressSetup (rom : Region → Prop) (w : Session) (b : Bool) (m : Arm64.Memory) : Prop where
  room : 1600 ≤ w.frame.child
  back : (link w.base .compress).toNat % 2 = 0
  stack : RAMWindow (Crypto.HMACSHA256.stackRegion w.frame.low 1600).base 1600
  point : ∀ i < 128, RAMWindow (pointSlot w.req.points i).base 144
  output : ∀ i < 128, RAMWindow (proofSlot w.req.out i).base 48
  frozen : ∀ p, (∃ r, rom r ∧ r.Contains p) → ¬(w.req.writable p ∨ w.frame.area.Contains p)
  image : ∀ u : CPU, w.StableAt m u → u.pc = w.compressBase →
    Crypto.BlsG1Compress.RISCV64.CommitmentImage rom w.compressBase u
  read : ∀ u : CPU, w.StableAt m u → ∀ p, (∃ r, rom r ∧ r.Contains p) →
    u.mem.canRead p 1 = true

theorem IntoCompress.regions (a : w.IntoCompress b s u es e) :
    Crypto.BlsG1Compress.RISCV64.input u = pointSlot w.req.points e ∧
    Crypto.BlsG1Compress.RISCV64.output u = proofSlot w.req.out e := by
  unfold Crypto.BlsG1Compress.RISCV64.input Crypto.BlsG1Compress.RISCV64.output
  rw [a.arg0,a.arg1];exact ⟨rfl,rfl⟩

theorem IntoCompress.scratch (a : w.IntoCompress b s u es e) (enough : 1600 ≤ w.frame.child) :
    Scratch w.frame (Crypto.BlsG1Compress.RISCV64.frame u) := by
  change Scratch w.frame (Crypto.HMACSHA256.stackRegion (u.reg 2#5) 1600)
  rw [Crypto.HMACSHA256.stackRegion,a.stack]
  exact w.layout.good.slice (below := 1600) (by decide) enough

structure ToCompress (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup) (m n : Arm64.Memory)
    (s u : CPU) (es : Events) (e : Nat) : Prop where
  launch : w.IntoCompress b s u es e
  stable : w.StableAt m u
  keep : Preserved w.req w.frame (view s) (view u)
  data : Encoding w.req st m n (view u) e
  bound : e < 128
  setup : CompressSetup rom w b m

variable {n' : Arm64.Memory}

def ToCompress.caller (x : ToCompress rom w b st m n s u es e) : Crypto.BlsG1Compress.RISCV64.Caller w.compressBase := by
  have h := x.launch
  have r := x.setup
  have l := w.layout
  have valid := l.valid
  have he := x.bound
  have a := h.regions
  have k := r.image u x.stable h.pc
  have inside (p) (hp : (Crypto.BlsG1Compress.RISCV64.frame u).Contains p) := l.child p ((h.scratch r.room).inside p hp)
  have pt (p) (hp : (pointSlot w.req.points e).Contains p) := valid.points_inside p (valid.point_inside he p hp)
  have result (p) (hp : (proofSlot w.req.out e).Contains p) := valid.proof_inside he p hp
  have no_write (p : Address) (hit : (Crypto.BlsG1Compress.RISCV64.scope w.compressBase u).exclusive p)
      (z : ∃ r, rom r ∧ r.Contains p) : False := by
    apply r.frozen p z
    rcases hit with out | frame
    · rw [a.2] at out
      exact .inl (.inr (.inr (result _ out)))
    · exact .inr (inside p frame)
  have disjoint : (Crypto.BlsG1Compress.RISCV64.input u).Disjoint (Crypto.BlsG1Compress.RISCV64.output u) := by
    rw [a.1,a.2];exact fun p hp => valid.scratchOut p ⟨pt p hp.1,result p hp.2⟩
  have si : (Crypto.BlsG1Compress.RISCV64.frame u).Disjoint (Crypto.BlsG1Compress.RISCV64.input u) := by
    rw [a.1];exact fun p hp => l.apart p (.inr (.inl (pt p hp.2))) (inside p hp.1)
  have so : (Crypto.BlsG1Compress.RISCV64.frame u).Disjoint (Crypto.BlsG1Compress.RISCV64.output u) := by
    rw [a.2];exact fun p hp => l.apart p (.inr (.inr (.inr (result p hp.2)))) (inside p hp.1)
  have canonical := x.data.canonical he
  have enough := Nat.le_trans r.room l.good.low_room
  have avail : 1600 ≤ (u.reg 2#5).toNat := by rw [h.stack];exact enough
  have align : (u.reg 2#5).toNat % 16 = 0 := by rw [h.stack];exact l.stack
  have back : (u.reg 1#5).toNat % 2 = 0 := by rw [h.ret];exact r.back
  refine {
    cpu := u
    atEntry := h.pc

    alignedReturn := back
    alignedStack := align
    stackRAM := by unfold Crypto.BlsG1Compress.RISCV64.frame;rw [h.stack];exact r.stack
    inputWindow := by rw [a.1];exact ⟨valid.point he,l.aligned.point _,r.point e he⟩
    outputWindow := by rw [a.2];exact ⟨valid.proof he,l.aligned.proof _,r.output e he⟩
    disjoint := disjoint
    stackInput := si
    stackOutput := so


    stackAvailable := avail
    noCodeWrite := fun p x y => no_write p x (k.codeROM p y)
    noConstantWrite := fun p x y => no_write p x (k.dataROM p y)
    readInput := by rw [a.1];exact fun p hp => h.ready.read p (.inl (.inl (.inr (.inl (pt p hp)))))
    readOutput := by rw [a.2];exact fun p hp => h.ready.read p (.inl (.inl (.inr (.inr (.inr (result p hp))))))
    writeOutput := by rw [a.2];exact fun p hp => h.ready.write p (.inl (.inr (.inr (result p hp))))
    readFrame := fun p hp => h.ready.read p (.inl (.inr (inside p hp)))
    writeFrame := fun p hp => h.ready.write p (.inr (inside p hp))
    readConstants := fun p hp => r.read u x.stable p (k.dataROM p hp)
    canonical := by rw [Crypto.BlsSkToPk.RISCV64.point_read,h.arg0];exact canonical
    validCode := k.validCode
    loaded := k.loaded
    placement := k.placement
    codeAligned := k.codeAligned
    affineConstants := k.affineConstants
    signWindow := k.signWindow
    signModulus := k.signModulus
    signInverse := k.signInverse
  }

#print axioms ToCompress.caller

end Session

end Crypto.Kzg.Fk20.RISCV64
