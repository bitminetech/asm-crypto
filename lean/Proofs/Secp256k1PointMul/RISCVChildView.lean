import Proofs.Secp256k1PointMul.RISCVChild
import Reference.Secp256k1PointMul
import Proofs.Secp256k1PointAdd.RISCVBorrowed
import Proofs.Secp256k1PointDouble.RISCVBorrowed
import Proofs.P256PointAffine.RISCVPowerView
import Proofs.P256PointAffine.RISCVPower

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (view view_pc view_mem view_register restricted_read8 restricted_read64
  restricted_read restricted_write restricted_exec)
open Crypto.P256.PointAffine.RISCV64 (view_limbs restore_power_view)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.Secp256k1.PointAdd (Montgomery)

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

private theorem read_view {scope : BorrowScope} {s : CPU} {r : Region}
    (read : Readable s.mem r) (inside : ∀ p, r.Contains p → scope.protected p) :
    Readable (view scope s).mem r := by
  refine ⟨read.valid, ?_⟩
  intro p hit
  rw [view_mem, restricted_read (fun i fit => ?_)]
  · exact read.read p hit
  · have zero : i = 0 := by omega
    subst i
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inside p hit

private theorem write_view {scope : BorrowScope} {s : CPU} {r : Region}
    (write : Writable s.mem r) (inside : ∀ p, r.Contains p → scope.exclusive p) :
    Writable (view scope s).mem r := by
  refine ⟨write.valid, ?_⟩
  intro p hit
  rw [view_mem, restricted_write (fun i fit => ?_)]
  · exact write.write p hit
  · have zero : i = 0 := by omega
    subst i
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inside p hit

private theorem loaded_view {scope : BorrowScope} {s : CPU} {bytes} {base : Addr}
    (data : loaded bytes base s) : loaded bytes base (view scope s) := by
  intro i fit
  simpa only [view_mem, restricted_read8] using data i fit

private theorem code_view {scope : BorrowScope} {s : CPU} {bytes} {base : Addr}
    (exec : CodeGrants bytes base s) (held : ∀ i < byteLength bytes, scope.protected (base + BitVec.ofNat 64 i)) :
    CodeGrants bytes base (view scope s) :=
  ⟨exec.align, by rw [view_mem, restricted_exec held]; exact exec.executable⟩

theorem narrow_double {base : Addr} {s : CPU} (c : PointDouble.RISCV64.Invocation base s)
    (valid : ∀ r, (PointDouble.RISCV64.codeRegion base r).Valid) :
    PointDouble.RISCV64.Invocation base (view (PointDouble.RISCV64.borrowScope base s) s) := by
  let scope := PointDouble.RISCV64.borrowScope base s
  have held (r : PointDouble.RISCV64.Routine) (i : Nat) (fit : i < byteLength r.bytes) :
      scope.protected (r.address base + BitVec.ofNat 64 i) :=
    .inl (.inr (.inr ⟨r, caller_region_contains_offset _ (valid r) i (by
      change i < byteLength r.bytes + 2
      omega)⟩))
  refine ⟨c.pc, c.stackAvailable, c.stackAligned, c.inputAligned, c.outputAligned, c.literalAligned,
    read_view c.input (fun _ h => .inl (.inl h)), write_view c.output (fun _ h => .inr h),
    read_view c.stackRead (fun _ h => .inr (.inl h)), write_view c.stackWrite (fun _ h => .inl h),
    read_view c.tableRead (fun _ h => .inl (.inr (.inl h))),
    c.separate, c.stackInput, c.stackOutput, c.stackTable, c.outputTable, ?_, ?_, ?_, loaded_view c.parentImage,
    code_view c.parentExec (held .parent), fun k => loaded_view (c.childImage k), fun k => code_view (c.childExec k) (held (.field k))⟩
  · rw [view_limbs]; exact c.primeWord
  · rw [view_mem, restricted_read64]; exact c.inverseWord
  · rw [view_limbs]; exact c.coefficientWord

theorem narrow_add {base : Addr} {s : CPU} (c : PointAdd.RISCV64.Invocation base s)
    (valid : ∀ r, (PointAdd.RISCV64.codeRegion base r).Valid) :
    PointAdd.RISCV64.Invocation base (view (PointAdd.RISCV64.borrowScope base s) s) := by
  let scope := PointAdd.RISCV64.borrowScope base s
  have held (r : PointAdd.RISCV64.Routine) (i : Nat) (fit : i < byteLength r.bytes) :
      scope.protected (r.address base + BitVec.ofNat 64 i) :=
    .inl (.inr (.inr (.inr ⟨r, caller_region_contains_offset _ (valid r) i (by
      change i < byteLength r.bytes + 2
      omega)⟩)))
  refine ⟨c.pc, c.stackAvailable, c.stackAligned, c.inputAligned, c.secondAligned, c.outputAligned, c.literalAligned,
    read_view c.input (fun _ h => .inl (.inl h)), read_view c.second (fun _ h => .inl (.inr (.inl h))),
    write_view c.output (fun _ h => .inr h), read_view c.stackRead (fun _ h => .inr (.inl h)),
    write_view c.stackWrite (fun _ h => .inl h), read_view c.tableRead (fun _ h => .inl (.inr (.inr (.inl h)))),
    c.separate, c.separateSecond, c.stackInput, c.stackSecond, c.stackOutput, c.stackTable, c.outputTable, ?_, ?_, ?_, loaded_view c.parentImage,
    code_view c.parentExec (held .parent), fun k => loaded_view (c.childImage k), fun k => code_view (c.childExec k) (held (.field k))⟩
  · rw [view_limbs]; exact c.primeWord
  · rw [view_mem, restricted_read64]; exact c.inverseWord
  · rw [view_limbs]; exact c.coefficientWord

private theorem double_point_view (scope : BorrowScope) (s : CPU) (p : Addr) :
    PointDouble.RISCV64.pointAt (view scope s) p = PointDouble.RISCV64.pointAt s p := by
  simp only [PointDouble.RISCV64.pointAt, view_limbs]

private theorem add_point_view (scope : BorrowScope) (s : CPU) (p : Addr) :
    PointAdd.RISCV64.pointAt (view scope s) p = PointAdd.RISCV64.pointAt s p := by
  simp only [PointAdd.RISCV64.pointAt, view_limbs]

structure DoubleData (base : Addr) (entry last : CPU) : Prop where
  invocation : PointDouble.RISCV64.Invocation (doubleBase base) entry
  body : PointDouble.RISCV64.CallSequence (doubleBase base) (List.finRange 18)
    (PointDouble.RISCV64.loadPoint entry) last
  exit : last.pc = doubleBase base + 334#64

structure AddData (base : Addr) (entry last : CPU) : Prop where
  invocation : PointAdd.RISCV64.Invocation (addBase base) entry
  body : PointAdd.RISCV64.CallSequence (addBase base) (List.finRange 33)
    (PointAdd.RISCV64.loadPoint entry) last
  exit : last.pc = addBase base + 598#64

theorem execute_double {base : Addr} {s : CPU} (c : PointDouble.RISCV64.Invocation (doubleBase base) s)
    (p : PointDouble.Point Montgomery) (raw : PointDouble.RISCV64.pointAt s (s.reg 10#5) = PointDouble.RISCV64.residues p)
    (valid : ∀ r, (PointDouble.RISCV64.codeRegion (doubleBase base) r).Valid) (link : s.reg 1#5 &&& ~~~(1#64) = s.reg 1#5) :
    ∃ t last, Replay (imagesAt base) s (PointDouble.RISCV64.invocationTrace
        (view (PointDouble.RISCV64.borrowScope (doubleBase base) s) s) last) t ∧ PointDouble.RISCV64.Result s t p ∧
      (∀ q, ¬(PointDouble.RISCV64.borrowScope (doubleBase base) s).exclusive q → t.mem.cells q = s.mem.cells q) ∧
      DoubleData base (view (PointDouble.RISCV64.borrowScope (doubleBase base) s) s) last := by
  let scope := PointDouble.RISCV64.borrowScope (doubleBase base) s
  let small := view scope s
  have invocation := narrow_double c valid
  obtain ⟨last, body, tailPC, intern, result⟩ := PointDouble.RISCV64.execute_invocation small p invocation
    (by simpa only [small, view_register, double_point_view] using raw) (by simpa only [small, view_register] using link)
  obtain ⟨t, path, same, outside⟩ := restore_power_view (embed_double (base := base) intern) s rfl
  have ⟨value, stk, success, ret, regs⟩ := result
  rw [same] at value stk success ret regs
  simp only [small, view_register, view_pc, double_point_view] at value stk success ret regs
  exact ⟨t, last, path, ⟨value, stk, success, ret, regs⟩, outside, invocation, body, tailPC⟩

theorem execute_add {base : Addr} {s : CPU} (c : PointAdd.RISCV64.Invocation (addBase base) s)
    (p q : Point) (raw : PointAdd.RISCV64.pointAt s (s.reg 10#5) = PointAdd.RISCV64.residues p)
    (raw2 : PointAdd.RISCV64.pointAt s (s.reg 11#5) = PointAdd.RISCV64.residues q)
    (valid : ∀ r, (PointAdd.RISCV64.codeRegion (addBase base) r).Valid) (link : s.reg 1#5 &&& ~~~(1#64) = s.reg 1#5) :
    ∃ t last, Replay (imagesAt base) s (PointAdd.RISCV64.invocationTrace
        (view (PointAdd.RISCV64.borrowScope (addBase base) s) s) last) t ∧ PointAdd.RISCV64.Result s t p q ∧
      (∀ q, ¬(PointAdd.RISCV64.borrowScope (addBase base) s).exclusive q → t.mem.cells q = s.mem.cells q) ∧
      AddData base (view (PointAdd.RISCV64.borrowScope (addBase base) s) s) last := by
  let scope := PointAdd.RISCV64.borrowScope (addBase base) s
  let small := view scope s
  have invocation := narrow_add c valid
  obtain ⟨last, body, tailPC, intern, result⟩ := PointAdd.RISCV64.execute_invocation small p q invocation
    (by simpa only [small, view_register, add_point_view] using raw)
    (by simpa only [small, view_register, add_point_view] using raw2)
    (by simpa only [small, view_register] using link)
  obtain ⟨t, path, same, outside⟩ := restore_power_view (embed_add (base := base) intern) s rfl
  have ⟨value, stk, success, ret, regs⟩ := result
  rw [same] at value stk success ret regs
  simp only [small, view_register, view_pc, add_point_view] at value stk success ret regs
  exact ⟨t, last, path, ⟨value, stk, success, ret, regs⟩, outside, invocation, body, tailPC⟩

end Crypto.Secp256k1.PointMul.RISCV64
