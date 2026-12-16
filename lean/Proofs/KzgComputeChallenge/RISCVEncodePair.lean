import Proofs.KzgComputeChallenge.RISCVEncodeAdmission

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s t u v : CPU} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Encoding (c : Invocation rom base s size) (u : CPU) : Prop where
  call : AtCall c u
  args : EncodeArgs base s u size
  intact : Intact c u
  anchor : Anchor s u
  link : u.reg 1#5 = base + 148#64
  digest : Digest s u size
  parsed : codeFor s = 0
  valid : pointCode s = 0

theorem Preserved.digest (kept : Preserved c u v) (h : AtCall c v) (old : Digest s u size) :
    Digest s v size := by
  unfold Digest
  rw [Crypto.Kzg.BlobToPoly.RISCV64.read_limbs_same (m := v.mem) (n := u.mem) h.ready.digest_valid
    (by change 32 ≤ 32;decide) (fun p hp => kept.scratch p (h.ready.digest_inside p hp))]
  exact old

abbrev EncodeRun {m : Machine} (load : EncodeLoad c) (a : Encoding c u)
    (env : Environment rom base s size) (tick : Nat) :=
  Crypto.Kzg.FrToBytes.RISCV64.Nested.Run (parent := scope rom base s size) (encodeInput load a.call a.args)
    env.schedule tick m

theorem encode_code (load : EncodeLoad c) (a : Encoding c u) (env : Environment rom base s size)
    (r : Crypto.Kzg.FrToBytes.RISCV64.Image) :
    ScheduledCode env.schedule r.bytes (r.address (encodeBase base)) u := by
  have img := load.placed u a.call.fixed
  have listed := rom_listed (s := s) (base := base) (load.covered.image r)
  have held (j : Nat) (hj : j < byteLength r.bytes + 2) :
      (scope rom base s size).protected (r.address (encodeBase base) + BitVec.ofNat 64 j) :=
    .inl (.inr ⟨_,listed,caller_region_contains_offset _ (c.mapping.constantsValid _ listed) j hj⟩)
  refine ⟨img.images r,img.placement r,fun j hj => held j (by omega),?_⟩
  intro n t ok
  exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _
    (fun j hj => (env.schedule.preserves n t _ (held j hj)).symm)).trans ok

theorem encoding_pair (same : Public s t size) (a : Encoding c u) (b : Encoding d v)
    (left : EncodeLoad c) (right : EncodeLoad d)
    (env : Environment rom base s size) (alt : Environment rom base t size) (tick : Nat)
    {m n : Machine} (bm : ScalarBoard m) (bn : ScalarBoard n) (am : StateAgrees m u) (an : StateAgrees n v) :
    ∃ events f g x y, EncodeRun (m := m) left a env tick events f x ∧
      EncodeRun (m := n) right b alt tick events g y := by
  have eq : Crypto.Kzg.FrToBytes.RISCV64.SamePublic (encodeInput left a.call a.args) (encodeInput right b.call b.args) :=
    ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
     a.args.input.trans ((congrArg (·.digest.base) same.areas).trans b.args.input.symm),
     a.args.dest.trans ((congrArg (·.output.base) same.areas).trans b.args.dest.symm),
     a.link.trans b.link.symm⟩
  have l := a.args.delegate a.call left.covered
  have r := b.args.delegate b.call right.covered
  obtain ⟨esl,f,x,pl⟩ := Crypto.Kzg.FrToBytes.RISCV64.Nested.run (parent := scope rom base s size)
    (encodeInput left a.call a.args) env.schedule tick m l.protects l.exclusive env.ram bm am (encode_code left a env)
  obtain ⟨esr,g,y,pr⟩ := Crypto.Kzg.FrToBytes.RISCV64.Nested.run (parent := scope rom base t size)
    (encodeInput right b.call b.args) alt.schedule tick n r.protects r.exclusive alt.ram bn an (encode_code right b alt)
  have trace := Crypto.Kzg.FrToBytes.RISCV64.Nested.public_events eq pl.fixed pr.fixed
  subst esr
  exact ⟨esl,f,g,x,y,pl,pr⟩

#print axioms encoding_pair
end Crypto.Kzg.ComputeChallenge.RISCV64
