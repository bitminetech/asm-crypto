import Proofs.KzgFk20.RISCVFftRun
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

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.RISCV64 (Invocation codeRegion inputRegion)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)

abbrev reverseBase (w : Session) := receiver w.base .reversal

structure ReversalImage (w : Session) (b : Bool) (s : CPU) : Prop where
  code : (codeRegion w.reverseBase).Valid
  apart : w.req.points.Disjoint (codeRegion w.reverseBase)
  count : Literal w.req w.frame w.count
  stride : Literal w.req w.frame w.stride
  length : (view s).read64 w.count = 128#64
  size : (view s).read64 w.stride = 144#64
  countRead : ∀ p, (Region.mk w.count 8).Contains p → s.mem.canRead p 1 = true
  strideRead : ∀ p, (Region.mk w.stride 8).Contains p → s.mem.canRead p 1 = true
  aligned : (link w.base .reversal).toNat % 2 = 0
  bytes : loaded Crypto.KzgBitReversal.riscvInstructions w.reverseBase s
  exec : CodeGrants Crypto.KzgBitReversal.riscvInstructions w.reverseBase s

theorem IntoReversal.arena_eq (a : w.IntoReversal b o s es e) :
    arena (s.reg 10#5) 7 144 = w.req.points := by
  rw [a.arg0];rfl

def IntoReversal.invocation (a : w.IntoReversal b o s es e) (r : w.ReversalImage b s) : Invocation w.reverseBase where
  cpu := s
  pc := a.pc
  bits := 7
  stride := 144
  bitsPositive := by decide
  bitsFit := by decide
  multiple := by decide
  arrayAligned := fun _ => by rw [a.arg0];exact w.layout.aligned.points
  arrayCode := by rw [a.arena_eq];exact r.apart

  stackAligned := by rw [a.stack];exact w.layout.stack
  codeValid := r.code
  lengthArg := by rw [a.arg1];exact r.length
  sizeArg := by rw [a.arg2];exact r.size
  extent := by rw [a.arena_eq];exact w.layout.valid.points
  readable := by
    rw [a.arena_eq];exact fun p hp => a.ready.read p (.inl (.inl (.inr (.inl (w.layout.valid.points_inside p hp)))))
  writable := by
    rw [a.arena_eq];exact fun p hp => a.ready.write p (.inl (.inl (w.layout.valid.points_inside p hp)))
  image := r.bytes
  executable := r.exec
  link := by rw [a.ret];exact r.aligned
  inputValid := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.arg1];exact r.count.valid
    · rw [a.arg2];exact r.stride.valid
  inputAlign := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.arg1];exact r.count.aligned
    · rw [a.arg2];exact r.stride.aligned
  arrayInput := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.arg1,a.arena_eq];exact fun p hp => r.count.work p ⟨hp.2,w.layout.valid.points_inside p hp.1⟩
    · rw [a.arg2,a.arena_eq];exact fun p hp => r.stride.work p ⟨hp.2,w.layout.valid.points_inside p hp.1⟩
  inputRead := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.arg1];exact r.countRead
    · rw [a.arg2];exact r.strideRead

#print axioms IntoReversal.invocation

end Session

end Crypto.Kzg.Fk20.RISCV64
