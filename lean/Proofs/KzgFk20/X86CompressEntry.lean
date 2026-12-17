import Proofs.KzgBlobToKzgCommitment.X86Compression
import Proofs.KzgFk20.X86ReversalRun
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)

abbrev compressBase (w : Session) := receiver w.adx w.base .compress

structure CompressSetup (rom : Region → Prop) (w : Session) (b : Bool) (m : Arm64.Memory) : Prop where
  room : 1392 ≤ w.frame.child
  target : Targets w
  back : canonical (link w.base .compress) = true
  frozen : ∀ p, (∃ r, rom r ∧ r.Contains p) → ¬(w.req.writable p ∨ w.frame.area.Contains p)
  image : ∀ u : Cpu, w.StableAt m u → u.rip = w.compressBase →
    Crypto.BlsG1Compress.X86_64.CommitmentImage rom w.compressBase u (w.auth b)
  read : ∀ p, (∃ r, rom r ∧ r.Contains p) →
    canonical p = true ∧ (w.auth b).readable p

theorem IntoCompress.regions (a : w.IntoCompress b s u es e) :
    Crypto.BlsG1Compress.X86_64.input u = pointSlot w.req.points e ∧
    Crypto.BlsG1Compress.X86_64.output u = proofSlot w.req.out e := by
  unfold Crypto.BlsG1Compress.X86_64.input Crypto.BlsG1Compress.X86_64.output
  rw [a.arg0,a.arg1];exact ⟨rfl,rfl⟩

theorem IntoCompress.scratch (a : w.IntoCompress b s u es e) (enough : 1392 ≤ w.frame.child) :
    Scratch w.frame (Crypto.BlsG1Compress.X86_64.frame u) := by
  change Scratch w.frame (Crypto.HMACSHA256.stackRegion (u.regs.get .rsp) 1384)
  rw [Crypto.HMACSHA256.stackRegion,a.stack,BitVec.sub_sub]
  exact w.layout.good.slice (below := 1392) (by decide) enough

structure ToCompress (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup) (m n : Arm64.Memory)
    (s u : Cpu) (es : Events) (e : Nat) : Prop where
  launch : w.IntoCompress b s u es e
  stable : w.StableAt m u
  keep : Preserved w.req w.frame (view s) (view u)
  data : Encoding w.req st m n (view u) e
  bound : e < 128
  setup : CompressSetup rom w b m

variable {n' : Arm64.Memory}

def ToCompress.caller (x : ToCompress rom w b st m n s u es e) : Crypto.BlsG1Compress.X86_64.Caller w.compressBase := by
  have h := x.launch
  have r := x.setup
  have l := w.layout
  have valid := l.valid
  have he := x.bound
  have a := h.regions
  have k := r.image u x.stable h.pc
  have inside (p) (hp : (Crypto.BlsG1Compress.X86_64.frame u).Contains p) := l.child p ((h.scratch r.room).inside p hp)
  have pt (p) (hp : (pointSlot w.req.points e).Contains p) := valid.points_inside p (valid.point_inside he p hp)
  have result (p) (hp : (proofSlot w.req.out e).Contains p) := valid.proof_inside he p hp
  have no_write (p : Address) (hit : (Crypto.BlsG1Compress.X86_64.scope w.compressBase u).exclusive p)
      (z : ∃ r, rom r ∧ r.Contains p) : False := by
    apply r.frozen p z
    rcases hit with out | frame
    · rw [a.2] at out
      exact .inl (.inr (.inr (result _ out)))
    · exact .inr (inside p frame)
  have disjoint : (Crypto.BlsG1Compress.X86_64.input u).Disjoint (Crypto.BlsG1Compress.X86_64.output u) := by
    rw [a.1,a.2];exact fun p hp => valid.scratchOut p ⟨pt p hp.1,result p hp.2⟩
  have si : (Crypto.BlsG1Compress.X86_64.frame u).Disjoint (Crypto.BlsG1Compress.X86_64.input u) := by
    rw [a.1];exact fun p hp => l.apart p (.inr (.inl (pt p hp.2))) (inside p hp.1)
  have so : (Crypto.BlsG1Compress.X86_64.frame u).Disjoint (Crypto.BlsG1Compress.X86_64.output u) := by
    rw [a.2];exact fun p hp => l.apart p (.inr (.inr (.inr (result p hp.2)))) (inside p hp.1)
  have canonical := x.data.canonical he
  have enough := Nat.le_trans r.room l.good.low_room
  have inc : Scratch w.frame (Crypto.BlsG1Compress.X86_64.incoming u) := by
    change Scratch w.frame ⟨u.regs.get .rsp,8⟩
    rw [h.stack]
    exact l.good.link r.target.room
  have avail : 1384 ≤ (u.regs.get .rsp).toNat := by
    rw [h.stack];have := Crypto.HMACSHA256.frame_base_end w.frame.low 8 (by omega);omega
  have align : (u.regs.get .rsp).toNat % 16 = 8 := by
    rw [h.stack,BitVec.toNat_sub,BitVec.toNat_ofNat];have := l.stack;omega
  have back : X86.canonical (u.mem.readSize .q (u.regs.get .rsp)) = true := by rw [h.ret];exact r.back
  refine {
    cpu := u
    atEntry := h.pc

    live := h.live
    alignedInput := by rw [a.1];exact l.aligned.point _
    alignedOutput := by rw [a.2];exact l.aligned.proof _
    validInput := by rw [a.1];exact valid.point he
    validOutput := by rw [a.2];exact valid.proof he

    authority := w.auth b
    stackAlign := align
    validReturn := inc.valid
    returnCanonical := back
    inputOutput := disjoint
    stackInput := si
    stackOutput := so
    returnOutput := by
      rw [a.2]
      exact fun p hp => l.apart p (.inr (.inr (.inr (result p hp.2)))) (l.child p (inc.inside p hp.1))
    readReturn := fun p hp => h.ready.read p (.inl (.inr (l.child p (inc.inside p hp))))

    stackAvailable := avail
    noCodeWrite := fun p x y => no_write p x (k.codeROM p y)
    noConstantWrite := fun p x y => no_write p x (k.dataROM p y)
    readInput := by rw [a.1];exact fun p hp => h.ready.read p (.inl (.inl (.inr (.inl (pt p hp)))))
    readOutput := by rw [a.2];exact fun p hp => h.ready.read p (.inl (.inl (.inr (.inr (.inr (result p hp))))))
    writeOutput := by rw [a.2];exact fun p hp => h.ready.write p (.inl (.inr (.inr (result p hp))))
    readFrame := fun p hp => h.ready.read p (.inl (.inr (inside p hp)))
    writeFrame := fun p hp => h.ready.write p (.inr (inside p hp))
    readConstants := fun p hp => r.read p (k.dataROM p hp)
    canonical := by rw [Crypto.BlsSkToPk.X86_64.point_read,h.arg0];exact canonical
    validCode := k.validCode
    loaded := k.loaded
    codeRights := k.codeRights
    childCanonical := k.childCanonical
    affineConstants := k.affineConstants
    signValid := k.signValid
    signAligned := k.signAligned
    signModulus := k.signModulus
  }

#print axioms ToCompress.caller

end Session

end Crypto.Kzg.Fk20.X86_64
