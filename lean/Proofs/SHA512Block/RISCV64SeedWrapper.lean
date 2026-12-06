import Proofs.SHA512Block.RISCV64SeedWrapperImages
import Proofs.SHA512Block.RISCV64SeedInitCall
import Proofs.SHA512Block.RISCV64SeedUpdateABI
import Proofs.SHA512Block.RISCV64SeedFinalizeABI

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64

def seedWrapperEntered (s : CPU) := execute (callerEnter 208) s
def seedWrapperInitEntry (s : CPU) := execute seedWrapperInit (seedWrapperEntered s)
def seedWrapperInitReturn (s : CPU) := Crypto.SHA512.RISCV64.rvRun (seedWrapperInitEntry s)
def seedWrapperUpdateEntry (s : CPU) := execute seedWrapperUpdate (seedWrapperInitReturn s)
def seedWrapperUpdateReturn (s : CPU) := seedUpdateReturned (seedWrapperUpdateEntry s)
def seedWrapperFinalEntry (s : CPU) := execute seedWrapperFinal (seedWrapperUpdateReturn s)
def seedWrapperFinalReturn (s : CPU) := seedFinalizeReturned (seedWrapperFinalEntry s)
def seedWrapperReturning (s : CPU) := execute seedFinalizeStatus (seedWrapperFinalReturn s)
def seedWrapperReturned (s : CPU) := execute (callerLeave 208) (seedWrapperReturning s)

structure SeedWrapperCallInputs (s : CPU) (seed : Vector UInt8 32) : Prop where
  init : SeedInitInput (seedWrapperInitEntry s)
  update : SeedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry s))
  updateSaved : SeedUpdateSaved (seedWrapperUpdateEntry s)
  final : SeedFinalizeInput (seedFinalizeEntered (seedWrapperFinalEntry s)) seed
  finalSaved : SeedFinalizeSaved (seedWrapperFinalEntry s)

theorem seedWrapperInit_pc (s : CPU) :
    (seedWrapperInitEntry s).pc = s.pc + 96#64 := by
  rw [seedWrapperInitEntry, (seedWrapperInit_effect _).1.pc, seedWrapperEntered,
    (caller_enter_execution s 208).2.1, BitVec.add_assoc]
  rfl

theorem seedWrapperUpdate_pc (s : CPU) (inv : SeedInitInput (seedWrapperInitEntry s)) :
    (seedWrapperUpdateEntry s).pc = s.pc + 176#64 := by
  have init := seedInitCall_result _ inv
  have returnPC : (seedWrapperInitReturn s).pc = (seedWrapperInitEntry s).reg 1#5 := init.returns
  rw [seedWrapperUpdateEntry, (seedWrapperUpdate_effect _).1.pc, returnPC, seedWrapperInitEntry,
    (seedWrapperInit_effect _).1.ra, seedWrapperEntered, (caller_enter_execution s 208).2.1,
    BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
  rfl

theorem seedWrapperFinal_pc (s : CPU) (seed : Vector UInt8 32) (inv : SeedWrapperCallInputs s seed) :
    (seedWrapperFinalEntry s).pc = s.pc + 384#64 := by
  have init := seedInitCall_result _ inv.init
  have update := seedUpdateCall_result _ inv.update inv.updateSaved
  have returnPC : (seedWrapperUpdateReturn s).pc = (seedWrapperUpdateEntry s).reg 1#5 := update.returns
  have initPC : (seedWrapperInitReturn s).pc = (seedWrapperInitEntry s).reg 1#5 := init.returns
  rw [seedWrapperFinalEntry, (seedWrapperFinal_effect _).1.pc, returnPC, seedWrapperUpdateEntry,
    (seedWrapperUpdate_effect _).1.ra, initPC, seedWrapperInitEntry,
    (seedWrapperInit_effect _).1.ra, seedWrapperEntered, (caller_enter_execution s 208).2.1,
    BitVec.add_assoc s.pc, BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
  rfl

end Crypto.SHA512Block.RISCV64
