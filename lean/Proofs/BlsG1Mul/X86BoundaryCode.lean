import Proofs.BlsG1Mul.X86StandardEntry
import Proofs.BlsG1Mul.X86StandardOnePhase
import Proofs.BlsG1Mul.X86ADXOnePhase
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax fillZ)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)

inductive InfinitySite where
  | entry | finish

open InfinitySite

def boundaryOneSetup (site : InfinitySite) (upper : Bool) : List Instr :=
  let (target, width, displacement) :=
    match site, upper with
    | entry, false => (0#64, 4, 63271#64)
    | entry, true => (48#64, 5, 63214#64)
    | .finish, false => (144#64, 8, 62804#64)
    | .finish, true => (192#64, 8, 62743#64)
  [⟨.lea .q .rcx {ripRel := true, disp := displacement},7⟩,
   ⟨.lea .q .rdx (fromReg .rsp target),width⟩]

def boundaryOne (site : InfinitySite) (upper : Bool) : List Instr :=
  boundaryOneSetup site upper ++ copyOne 6

def boundaryZeroSetup (site : InfinitySite) : List Instr :=
  let (target, width) := match site with | .entry => (96#64,5) | .finish => (240#64,8)
  [⟨.lea .q .rcx (fromReg .rsp target),width⟩, clearEax]

def boundaryZero (site : InfinitySite) : List Instr :=
  boundaryZeroSetup site ++ fillZ 6

def seedCounter : List Instr := [⟨.mov .d (.reg .r12) (.imm 255#64),6⟩]

def finalArguments : List Instr :=
  [⟨.lea .q .rdi (fromReg .rsp 0#64),4⟩, ⟨.lea .q .rsi (fromReg .rsp 144#64),8⟩,
   ⟨.lea .q .rdx (fromReg .rbx 0#64),3⟩]

set_option maxRecDepth 19000
set_option maxHeartbeats 16000000

theorem boundary_partition :
    enter = callerEnter 440#64 7 ++ enterPointers ++
      boundaryOne entry false ++ boundaryOne entry true ++ boundaryZero entry ++ seedCounter ∧
    finish = boundaryOne InfinitySite.finish false ++ boundaryOne InfinitySite.finish true ++
      boundaryZero InfinitySite.finish ++ finalArguments ∧
    leave = [clearEax] ++ returnCode 440#64 7 := by decide +kernel

theorem adx_boundary_partition :
    ADX.enter = callerEnter 440#64 7 ++ enterPointers ++
      boundaryOne entry false ++ boundaryOne entry true ++ boundaryZero entry ++ seedCounter ∧
    ADX.finish = boundaryOne InfinitySite.finish false ++ boundaryOne InfinitySite.finish true ++
      boundaryZero InfinitySite.finish ++ finalArguments ∧
    ADX.leave = [clearEax] ++ returnCode 440#64 7 := by decide +kernel

theorem boundary_checked :
    checkFragment 0 (callerEnter 440#64 7) = true ∧
    checkFragment 17 enterPointers = true ∧
    checkFragment 26 (boundaryOne entry false) = true ∧
    checkFragment 83 (boundaryOne entry true) = true ∧
    checkFragment 141 (boundaryZero entry) = true ∧
    checkFragment 190 seedCounter = true ∧
    checkFragment 493 (boundaryOne InfinitySite.finish false) = true ∧
    checkFragment 554 (boundaryOne InfinitySite.finish true) = true ∧
    checkFragment 615 (boundaryZero InfinitySite.finish) = true ∧
    checkFragment 667 finalArguments = true ∧
    checkFragment 687 ([clearEax] ++ returnCode 440#64 7) = true := by decide +kernel

theorem adx_boundary_checked :
    ADX.checkFragment 0 (callerEnter 440#64 7) = true ∧
    ADX.checkFragment 17 enterPointers = true ∧
    ADX.checkFragment 26 (boundaryOne entry false) = true ∧
    ADX.checkFragment 83 (boundaryOne entry true) = true ∧
    ADX.checkFragment 141 (boundaryZero entry) = true ∧
    ADX.checkFragment 190 seedCounter = true ∧
    ADX.checkFragment 493 (boundaryOne InfinitySite.finish false) = true ∧
    ADX.checkFragment 554 (boundaryOne InfinitySite.finish true) = true ∧
    ADX.checkFragment 615 (boundaryZero InfinitySite.finish) = true ∧
    ADX.checkFragment 667 finalArguments = true ∧
    ADX.checkFragment 687 ([clearEax] ++ returnCode 440#64 7) = true := by decide +kernel

#print axioms boundary_partition
#print axioms adx_boundary_partition
#print axioms boundary_checked
#print axioms adx_boundary_checked
end Crypto.BlsG1Mul.Standard.X86_64
