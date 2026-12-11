import Proofs.BlsFpFromBytes64.RISCVMulPath
import Proofs.BlsFpAdd.RISCVStandardEqual

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus Words)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFpAdd (addResidues)
open Crypto.BlsFpAdd.RISCV64.Standard (entryConstantAddr EntryGrants entry_grants)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)

theorem add_pool_address {base : Addr} {t u : CPU} (call : Entered .sum base t u) :
    entryConstantAddr u.pc = (tableRegion base .addModulus).base := by
  rw [call.code]
  rfl

theorem add_grants {base : Addr} (c : Invocation base) {t u : CPU} {events : List (List Access)}
    (past : Path c.cpu c.cpu events u) (ptr : Pointers c.cpu t) (call : Entered .sum base t u) :
    EntryGrants u := by
  obtain ⟨dst, left, right⟩ := child_pointers ptr call
  have locA : u.reg 10#5 = (childLeft c.cpu .sum).base := left
  have locB : u.reg 11#5 = (childRight base c.cpu .sum).base := right
  have locOut : u.reg 12#5 = (childOutput c.cpu .sum).base := dst
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro off aligned fits
    rw [locA]
    exact past.keeps_grant _ (double_read_window (child_left_valid c .sum) (child_left_aligned c .sum)
      (child_left_read c .sum) off aligned fits)
  · intro off aligned fits
    rw [locB]
    exact past.keeps_grant _ (double_read_window (child_right_valid c .sum) (child_right_aligned c .sum)
      (child_right_read c .sum) off aligned fits)
  · intro off aligned fits
    change Access.permitted u.mem (.read (entryConstantAddr u.pc + BitVec.ofNat 64 off) .double) = true
    rw [add_pool_address call]
    exact past.keeps_grant _ (double_read_window (c.tableValid .addModulus) (c.tableAligned .addModulus)
      (c.readTable .addModulus) off aligned fits)
  · intro off aligned fits
    rw [locOut]
    exact past.keeps_grant _ (double_write_window (child_output_valid c .sum) (child_output_aligned c .sum)
      (child_output_write c .sum) off aligned fits)

abbrev addCode := Crypto.BlsFpAdd.RISCV64.Standard.fullCode

structure AddResult (entry out : CPU) : Prop where
  memory : out.mem = writeWords entry.mem (entry.reg 12#5)
    (addResidues (readLimbs entry.mem (entry.reg 10#5)) (readLimbs entry.mem (entry.reg 11#5)))
  pc : out.pc = entry.reg 1#5 &&& 18446744073709551614#64
  stack : out.reg 2#5 = entry.reg 2#5
  status : out.reg 10#5 = 0

theorem execute_add {base : Addr} (c : Invocation base) {t u : CPU} {events : List (List Access)}
    (past : Path c.cpu c.cpu events u) (ptr : Pointers c.cpu t) (call : Entered .sum base t u)
    (left : (readLimbs u.mem (u.reg 10#5)).value < modulus)
    (right : (readLimbs u.mem (u.reg 11#5)).value < modulus) :
    Path c.cpu u (observations addCode u) (runDecoded addCode u) ∧ AddResult u (runDecoded addCode u) := by
  have atAdd : u.pc = Image.add.addr c.cpu := by
    rw [call.code, Image.addr, c.pc]; rfl
  have pool : readLimbs u.mem (entryConstantAddr u.pc) = Crypto.BlsFpNeg.modulusWords := by
    rw [add_pool_address call]
    exact (keep_table_limbs c past .addModulus).trans c.addModulus
  obtain ⟨mem, ret, sp, status⟩ := Crypto.BlsFpAdd.RISCV64.Standard.entry_serial u pool left right
  exact ⟨Path.one (past.keeps_placed (original_placed c)) .add Crypto.BlsFpAdd.RISCV64.Standard.checked_image
    (by simpa using atAdd) (entry_grants (add_grants c past ptr call)), ⟨mem, ret, sp, status⟩⟩

end Crypto.BlsFpFromBytes64.RISCV64
