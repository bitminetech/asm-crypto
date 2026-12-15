import Proofs.Secp256k1Decompress.X86Native
import Proofs.HMACSHA256.BorrowedNative
namespace Crypto.Secp256k1.Decompress.X86_64
open X86
open Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 23000
set_option maxHeartbeats 240000

def codeRegion (base : Val) (r : Image) : Region := ⟨(family base).address r, byteLength ((family base).bytes r)⟩
def borrowScope (base : BitVec 64) (s : Cpu) : BorrowScope where
  shared p := (∃ r : Image, (codeRegion base r).Contains p) ∨
    (returnBuffer s).Contains p ∨ (inputBuffer s).Contains p ∨ (modulusTable base).Contains p ∨
    (sevenTable base).Contains p ∨ (exponentTable base).Contains p ∨
    (affineModulusTable base).Contains p ∨ (affineExponentTable base).Contains p
  exclusive p := (stackBuffer s).Contains p ∨ (outputBuffer s).Contains p

structure Call (base : BitVec 64) where
  cpu : Cpu
  authority : Authority
  invocation : Invocation base authority cpu
  codeExtent : ∀ r, (codeRegion base r).Valid
  separated : ∀ p, (borrowScope base cpu).exclusive p → ¬(borrowScope base cpu).shared p
  permissions : ScopedAuthority (borrowScope base cpu) authority

abbrev Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (borrowScope base c.cpu)

theorem code_held {base : Val} (c : Call base) (i : Image) (j : Nat)
    (inside : j < byteLength ((family base).bytes i)) :
    (borrowScope base c.cpu).protected ((family base).address i + BitVec.ofNat 64 j) :=
  .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeExtent i) j inside⟩)

open Crypto.X86_64 (byteView)

attribute [local irreducible] reference inputBytes

theorem agrees.transfer {s : Cpu} {x y : BitVec 64} {m n : Arm64.Memory}
    (before : agrees s x m) (status : y = x) (valid : (outputBuffer s).Valid)
    (cells : ∀ p, (outputBuffer s).Contains p → n.cells p = m.cells p) :
    agrees s y n := by
  exact matchesOutput.transfer before status valid rfl cells

attribute [local irreducible] agrees

structure Outcome {base : BitVec 64} (c : Call base) (out : Cpu) : Prop where
  functional : agrees c.cpu (out.regs.get .rax) (byteView out.mem)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  live : out.ms = none
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

end Crypto.Secp256k1.Decompress.X86_64
