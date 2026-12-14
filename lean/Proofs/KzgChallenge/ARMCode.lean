import Proofs.KzgChallenge.ARMCallSites
import Models.KzgChallengeImage
import Proofs.HMACSHA256.ARM64Frame
import Proofs.ARM64.LinkedExecution

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.ARM64.Imported (runDecoded)

def codeAt (image : LinkedImage) (base : BitVec 64) : Arm64.Program :=
  { Arm64.Program.ofSvc Arm64.noSyscalls with
    base := base
    code := image.code.toList.map UInt8.toBitVec }

def decodeAt (image : LinkedImage) (offset : Nat) : Option Instr :=
  ((codeAt image 0#64).readWordOff offset).bind Arm64.decode

def decodeRoutine (image : LinkedImage) : Option (List Instr) :=
  (List.range 58).mapM fun index => decodeAt image (4 * index)

def move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def header : List Instr := [
  move .x19 .x3,
  move .x20 .x0,
  move .x21 .x1,
  .addSubImm .W64 .ADD .x22 .x2 8 false,
  .moveWide .W64 .MOVZ .x9 128 0,
  .moveWide .W64 .MOVK .x9 2 16,
  .moveWide .W64 .MOVZ .x10 24 0,
  .stp .W64 .x9 .x10 (.Offset .x22 0),
  .moveWide .W64 .MOVZ .x9 80 0,
  .moveWide .W64 .MOVK .x9 2 16,
  .str .X64 .x9 (.Offset .x22 16),
  .adr false .x9 0x40f4,
  .ldp .W64 false .x10 .x11 (.Offset .x9 0),
  .stp .W64 .x10 .x11 (.Offset .x22 24),
  .moveWide .W64 .MOVZ .x10 16 48,
  .stp .W64 .xzr .x10 (.Offset .x22 40),
  .addSubImm .W64 .ADD .x10 .x22 56 false,
  move .x11 .x20,
  .moveWide .W64 .MOVZ .x12 8192 0]

def copyBlobBlock : List Instr := [
  .ldp .W64 false .x13 .x14 (.PostIndex .x11 16),
  .stp .W64 .x13 .x14 (.PostIndex .x10 16),
  .addSubImm .W64 .SUBS .x12 .x12 1 false,
  .bCond .NE (-12#64)]

def copyCommitment : List Instr := [
  .ldp .W64 false .x13 .x14 (.Offset .x21 0),
  .stp .W64 .x13 .x14 (.Offset .x10 0),
  .ldp .W64 false .x13 .x14 (.Offset .x21 16),
  .stp .W64 .x13 .x14 (.Offset .x10 16),
  .ldp .W64 false .x13 .x14 (.Offset .x21 32),
  .stp .W64 .x13 .x14 (.Offset .x10 32)]

def callArguments (first : Reg) : List Instr :=
  if first = .x19 then Qualified.CallSite.digest.arguments
  else Qualified.CallSite.sha.arguments

def call (site : Nat) (target : Int) : Instr := .bl (BitVec.ofInt 64 (target - site))

def instructions (image : LinkedImage) : List Instr :=
  saveCode 96 ++ Qualified.checkOps ++ header ++ copyBlobBlock ++ copyCommitment ++ callArguments .x22 ++
    [call shaCallOffset image.shaOffset] ++ callArguments .x19 ++
    [call 192 image.digestOffset, .b 8#64, Qualified.setShort] ++ restoreCode 96

abbrev Image := Qualified.Profile

def Qualified.Profile.linked (p : Qualified.Profile) : LinkedImage where
  code := ⟨p.delivery.instructions⟩
  shaOffset := p.delivery.shaDelta
  digestOffset := p.delivery.digestDelta

theorem exact_decode (image : Image) :
    decodeRoutine image.linked = some (instructions image.linked) := by
  cases image <;> decide +kernel

theorem call_addresses (site : Nat) (offset : Int) (s : Arm64.State) (base : BitVec 64)
    (atSite : s.pc = base + BitVec.ofNat 64 site) :
    runDecoded [call site offset] s =
      (s.writeReg64 .lr (base + BitVec.ofNat 64 (site + 4))).setPC
        (base + BitVec.ofInt 64 offset) := by
  have link : s.pc + 4#64 = base + BitVec.ofNat 64 (site + 4) := by
    rw [atSite, BitVec.ofNat_add, BitVec.add_assoc]
  have target : s.pc + BitVec.ofInt 64 (offset - site) = base + BitVec.ofInt 64 offset := by
    rw [atSite, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    rw [show (site : Int) + (offset - site) = offset by omega]
  change (s.writeReg64 .lr (s.pc + 4#64)).setPC
    (s.pc + BitVec.ofInt 64 (offset - site)) = _
  rw [link, target]

end Crypto.Kzg.Challenge.ARM64
