import Proofs.BlsXmd.ARMLoop

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.SHA (PreservedVectors)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events : List InstructionObservation} {a : ByteArray}

variable {d : Context} {q : Plan d} {trace : List InstructionObservation}

structure SamePublic (p : Plan c) (q : Plan d) : Prop where
  image : c.image = d.image
  base : c.base = d.base
  sp : p.sp = q.sp
  work : p.work = q.work
  uniform : p.uniform = q.uniform
  n : p.n = q.n
  msg : p.msg.size = q.msg.size
  dst : p.dst.size = q.dst.size

theorem SamePublic.suffix (h : SamePublic p q) : p.suffix.size = q.suffix.size := by
  simp only [Plan.suffix,tagged,ByteArray.size_append,tag_size,h.dst]

theorem SamePublic.buffer (h : SamePublic p q) : p.buf = q.buf := by rw [Plan.buf,Plan.buf,h.work]

theorem SamePublic.index (h : SamePublic p q) : p.indexLog = q.indexLog := by
  simp only [Plan.indexLog,Plan.data,Plan.buf,h.work,h.sp,h.base,h.suffix]

theorem SamePublic.output (h : SamePublic p q) (i : Nat) : p.publishLog i = q.publishLog i := by
  simp only [Plan.publishLog,Plan.outputLog,Plan.nextPC,h.base,h.sp,h.uniform,h.n,h.work]

theorem SamePublic.again (h : SamePublic p q) : p.repeatLog = q.repeatLog := by
  simp only [Plan.repeatLog,Plan.data,Plan.buf,h.base,h.sp,h.work]

theorem SamePublic.cost (h : SamePublic p q) (site : HashSite) (n : Nat) :
    p.cost site n = q.cost site n := by
  simp only [Plan.cost,h.image,h.sp,h.buffer,h.base]

theorem SamePublic.round_bound (h : SamePublic p q) : p.roundCost = q.roundCost := by
  simp only [Plan.roundCost,h.cost,h.suffix]

theorem SamePublic.block (h : SamePublic p q) (one : HashLog p .block (33+p.suffix.size) events)
    (two : HashLog q .block (33+q.suffix.size) trace) : events = trace := by
  rw [h.suffix] at one
  exact one.public two h.image h.base h.sp h.buffer

theorem LoopTrace.public (h : SamePublic p q) (left : LoopTrace p i events)
    (right : LoopTrace q i trace) : events = trace := by
  induction left generalizing trace with
  | last _ finish call =>
    rw [h.n] at finish
    cases right with
    | last _ _ other => rw [h.index,h.block call other,h.output]
    | more next _ _ => omega
  | more active call _ ih =>
    rw [h.n] at active
    cases right with
    | last _ endAt _ => omega
    | more _ other rest => rw [h.index,h.block call other,h.output,h.again,ih rest]

#print axioms SamePublic.suffix
#print axioms SamePublic.buffer
#print axioms SamePublic.index
#print axioms SamePublic.output
#print axioms SamePublic.again
#print axioms SamePublic.cost
#print axioms SamePublic.round_bound
#print axioms SamePublic.block
#print axioms LoopTrace.public

end Crypto.BlsXmd.ARM64
