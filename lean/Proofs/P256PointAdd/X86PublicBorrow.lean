import Proofs.P256PointAdd.X86InvocationTrace

namespace Crypto.P256.PointAdd.X86_64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open X86
open Crypto.Baseline (Authority BorrowScope Region CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment ReportedAccess platformState byteView)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

def codeRegion (base : Val) (r : Image) : Region := ⟨r.address base, byteLength r.bytes⟩

def borrowScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (inputRegion s).Contains p ∨ (secondRegion s).Contains p ∨ (tableAt base).Contains p ∨
    (returnBuffer s).Contains p ∨ ∃ r, (codeRegion base r).Contains p
  exclusive p := (reserved s).Contains p ∨ (outputBuffer s).Contains p

theorem execute_borrowed_invocation {base : Val} {a : Authority} (s : Cpu) (first second : Point Montgomery)
    (c : Invocation base a s) (rights : ScopedAuthority (borrowScope base s) a)
    (raw : pointAt s (s.regs.get .rdi) = residues first)
    (rawSecond : pointAt s (s.regs.get .rsi) = residues second) :
    ∃ out events, LinkedReplay (family base) a s events out ∧ Result s out first second ∧
      platformState out = platformState s ∧
      (∀ p, ¬(borrowScope base s).exclusive p → out.mem.read p = s.mem.read p) ∧
      ∀ e ∈ events, CallAccess (borrowScope base s) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨_, _, _, _, _, path, result⟩ := execute_invocation s first second c raw rawSecond
  exact ⟨_, _, path, result, path.keeps_platform,
    fun p apart => path.keeps_unwritable p (fun hit => apart (rights.write p hit)), path.borrowed_accesses rights⟩

theorem observable_result {base : Val} {a : Authority} {s out : Cpu} {first second : Point Montgomery}
    (c : Invocation base a s) (result : Result s out first second) (memory : Mem)
    (agree : KeepsBorrowed (borrowScope base s) out.mem.read memory.read) :
    Result s {out with mem := memory} first second := by
  let actual : Cpu := {out with mem := memory}
  have stable (p : Val) (inside : (outputBuffer s).Contains p) :
      (byteView actual.mem).cells p = (byteView out.mem).cells p :=
    byte_cells _ _ _ (agree p (Or.inr (Or.inr inside)))
  have read (off : Nat) (fits : off + 32 ≤ 96) := Crypto.P256.PointLoad.read_limbs_on c.output.valid stable off fits
  have value : pointAt actual (s.regs.get .rdx) = pointAt out (s.regs.get .rdx) := by
    unfold pointAt
    have x : readLimbs (byteView actual.mem) (s.regs.get .rdx) = readLimbs (byteView out.mem) (s.regs.get .rdx) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read 0 (by decide)
    have y : readLimbs (byteView actual.mem) (s.regs.get .rdx + 32#64) =
        readLimbs (byteView out.mem) (s.regs.get .rdx + 32#64) := read 32 (by decide)
    have z : readLimbs (byteView actual.mem) (s.regs.get .rdx + 64#64) =
        readLimbs (byteView out.mem) (s.regs.get .rdx + 64#64) := read 64 (by decide)
    rw [x, y, z]
  exact ⟨value.trans result.value, result.stack, result.success, result.returns, result.restored, result.running⟩

theorem execute_scheduled_invocation {base : Val} {a : Authority} (s : Cpu) (first second : Point Montgomery)
    (c : Invocation base a s) (rights : ScopedAuthority (borrowScope base s) a)
    (codeValid : ∀ r : Image, (codeRegion base r).Valid)
    (raw : pointAt s (s.regs.get .rdi) = residues first)
    (rawSecond : pointAt s (s.regs.get .rsi) = residues second) (env : Environment (borrowScope base s))
    (tick : Nat) (memory : Mem) (agree : KeepsBorrowed (borrowScope base s) s.mem.read memory.read) :
    ∃ out events, LinkedSchedule (family base) a env tick {s with mem := memory} events out ∧ Result s out first second ∧
      ∀ e ∈ events, CallAccess (borrowScope base s) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨_, events, path, result, _, _, authorized⟩ :=
    execute_borrowed_invocation s first second c rights raw rawSecond
  have images (r : Image) (j : Nat) (inside : j < byteLength r.bytes) :
      (borrowScope base s).protected (r.address base + BitVec.ofNat 64 j) :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, caller_region_contains_offset _ (codeValid r) j inside⟩))))
  obtain ⟨actual, run, unchanged⟩ := path.scheduled env rights images tick memory agree
  exact ⟨_, events, run, observable_result c result actual unchanged, authorized⟩

end Crypto.P256.PointAdd.X86_64
