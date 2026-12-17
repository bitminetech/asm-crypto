import Proofs.KzgBlobToKzgCommitment.X86Bridge
import Proofs.KzgBlobToKzgCommitment.X86LinearPair
import Proofs.KzgG1Lincomb.X86Equal
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)

def Placement (_ : Invocation rom profile base s size) :=
  G1Lincomb.X86_64.CodeHeld profile.adx (lincombBase base) (scope rom profile base s size)

variable {st : TrustedSetup} {blob : Blob}
structure LinearReturn (c : Invocation rom profile base s size) (st : TrustedSetup) (blob : Blob) (u v : Cpu) : Prop where
  idle : Idle c v
  resume : Resume s u v
  pc : v.rip = u.mem.readSize .q (u.regs.get .rsp)
  dest : v.regs.get .r13 = u.regs.get .r13
  point : v.regs.get .r14 = u.regs.get .r14
  valid : Crypto.BlsG1Neg.Valid (readPoint (G1Lincomb.X86_64.view v) (buffers s size).point.base)
  value : reference size st blob = (0,some ⟨Crypto.BlsG1Compress.reference
    (readPoint (G1Lincomb.X86_64.view v) (buffers s size).point.base)⟩)

structure LinearRun (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (es : Trace) (v : Cpu) : Prop where
  path : G1Lincomb.X86_64.Schedule profile.adx (lincombBase base) (freezeReturn c.authority u) env tick u es v
  rights : Allowed rom profile base s size es

theorem realize_linear (env : Environment c) (tick : Nat)
    (place : Placement c)
    {es : Trace} {x : Cpu} (h : LinearEntry c st blob u)
    (before : Intact c u)
    (path : G1Lincomb.X86_64.LocalPath (nested profile c.authority u) u es x)
    (res : G1Lincomb.X86_64.Result (nested profile c.authority u) x) :
    ∃ out, LinearRun c env tick u es out ∧ LinearReturn c st blob u out := by
  obtain ⟨_,valid,value⟩ := h.value res

  have rights : ScopedAuthority (scope rom profile base s size) (freezeReturn c.authority u) :=
    ⟨c.permissions.read,fun p hp => c.permissions.write p hp.1,c.permissions.exec⟩
  have held : G1Lincomb.X86_64.CodeHeld profile.adx u.rip (scope rom profile base s size) := by
    rw [h.args.pc]
    exact place
  obtain ⟨m,run,same⟩ := path.scheduled env rights held tick u.mem (fun _ _ => rfl)
  have start : ({u with mem := u.mem} : Cpu) = u := by cases u; rfl
  change G1Lincomb.X86_64.Schedule profile.adx u.rip (freezeReturn c.authority u)
    env tick {u with mem := u.mem} es {x with mem := m} at run
  rw [start,h.args.pc] at run
  let out : Cpu := {x with mem := m}
  have intact : Intact c out := by
    constructor
    · intro p hit
      exact (same p (.inl hit)).trans ((path.keeps_unwritable p (fun w =>
        c.mapping.apart p hit (rights.write p w))).trans (before.shared p hit))
    · intro p hit
      have localHit := saves_inside c p hit
      refine (same p (.inr (.inl (c.local_inside p localHit)))).trans
        ((path.keeps_unwritable p ?_).trans (before.saved p hit))
      intro w
      apply w.2
      rw [h.call.protect]
      exact localHit
  have point : readPoint (G1Lincomb.X86_64.view out) (buffers s size).point.base =
      readPoint (G1Lincomb.X86_64.view x) (buffers s size).point.base := by
    apply G1Fft.same_point h.call.ready.point_valid rfl
    exact fun p hit => same_cell_of_read (same p (.inr (.inr (.inl (h.call.ready.point_inside p hit)))))
  have stack : out.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    change x.regs.get .rsp = _
    have eq : x.regs.get .rsp = u.regs.get .rsp + 8#64 := res.stack
    rw [eq,h.call.stack,localStack]
    bv_decide
  refine ⟨out,⟨run,path.borrowed_accesses rights⟩,⟨⟨intact⟩,⟨stack,res.live,path.keeps_platform⟩,
    res.pc,res.saved 3,res.saved 4,?_,?_⟩⟩
  · rw [point];exact valid
  · rw [point];exact value

#print axioms realize_linear
end Crypto.Kzg.BlobToKzgCommitment.X86_64
