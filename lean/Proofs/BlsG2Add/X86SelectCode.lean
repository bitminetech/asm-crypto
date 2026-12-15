import Proofs.BlsG2Add.X86PlanRun
import Proofs.BlsG2Double.X86Select

set_option autoImplicit false
set_option maxRecDepth 23000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (fromReg relative)
open Crypto.BlsG2Double.X86_64 (testWord compare)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Keccak256 (byteLength)

def zeroReg (r : GPR) : Instr := ⟨.bin .xor .d (.reg r) (.reg r),2⟩

def xorQ (dst src : GPR) : Instr := ⟨.bin .xor .q (.reg dst) (.reg src),3⟩

def maskCode (r : GPR) := [compare,setZero r,extendZero r,negateMask r]

def scanInit (r : GPR) : List Instr := [⟨.lea .q .rcx (fromReg r 192),7⟩,zeroReg .rax]

def scanCode (r dst : GPR) : List Instr := scanInit r ++ (List.replicate 12 testWord).flatten ++ maskCode dst

def loadQ (d : GPR) (src : Ea) (len : Nat) : Instr := ⟨.mov .q (.reg d) (.mem src),len⟩
def storeQ (d : Ea) (src : GPR) (len : Nat) : Instr := ⟨.mov .q (.mem d) (.reg src),len⟩
def leaQ (d : GPR) (src : Ea) (len : Nat) : Instr := ⟨.lea .q d src,len⟩

def comparePair : List Instr :=
  [loadQ .r8 (fromReg .rcx) 3,⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx)),3⟩,
    ⟨.bin .or .q (.reg .rax) (.reg .r8),3⟩,leaQ .rcx (fromReg .rcx 8) 4,leaQ .rdx (fromReg .rdx 8) 4]

def compareCode (left right : Val) (dst : GPR) : List Instr :=
  [leaQ .rcx (fromReg .rsp left) 8,leaQ .rdx (fromReg .rsp right) 8,zeroReg .rax] ++
    (List.replicate 12 comparePair).flatten ++ maskCode dst

def indexed (base : GPR) (offset : Val := 0) : Ea := {base := some base,index := some .rcx,disp := offset}

def selectWith (source : Ea) (len : Nat) (r : GPR) : List Instr :=
  [loadQ .rdx source len,xorQ .rdx .rax,⟨.bin .and .q (.reg .rdx) (.reg r),3⟩,xorQ .rax .rdx]

def selectCycle : List Instr := [loadQ .rax (indexed .r13) 5] ++
  selectWith (indexed .rsp) 4 .r15 ++ selectWith (indexed .rsp 768) 8 .r14 ++
  selectWith (indexed .rbx) 4 .r11 ++ selectWith (indexed .rbp) 5 .r10 ++
  [storeQ (indexed .r12) .rax 4,⟨.bin .add .q (.reg .rcx) (.imm 8),4⟩,
    ⟨.bin .cmp .q (.reg .rcx) (.imm 288),7⟩,⟨.jcc .ne (-79#64),2⟩]

def release : List Instr := zeroReg .rax :: returnCode 1064#64 7

def fillOne (pc : Nat) (offset : Val) : List Instr :=
  [leaQ .rcx (relative (BitVec.ofInt 64 (x86MontgomeryOneDelta - pc - 7))) 7,
    leaQ .rdx (fromReg .r13 offset) 4] ++
    ((List.range 6).map fun i =>
      [loadQ .rax (fromReg .rcx (BitVec.ofNat 64 (8 * i))) (if i = 0 then 3 else 4),
       storeQ (fromReg .rdx (BitVec.ofNat 64 (8 * i))) .rax (if i = 0 then 3 else 4)]).flatten

def zeroWords (offset : Val) (width count : Nat) : List Instr :=
  [leaQ .rcx (fromReg .r13 offset) width,zeroReg .rax] ++
    (List.replicate count [storeQ (fromReg .rcx) .rax 3,leaQ .rcx (fromReg .rcx 8) 4]).flatten

def fillCode : List Instr :=
  [⟨.un .not .q (.reg .r14),3⟩,leaQ .r13 (fromReg .rsp 288) 8] ++
    fillOne 1485 0 ++ zeroWords 48 4 6 ++ fillOne 1590 96 ++ zeroWords 144 7 18 ++ [zeroReg .rcx]

def boundFragment : Nat → List Instr → Bool
  | _,[] => true
  | off,i::tail => decide (decodeAt off = some i) && boundFragment (off + i.len) tail

theorem exact_selector :
    boundFragment 200 (compareCode 192 288 .r14 ++ compareCode 384 480 .r15) = true ∧
    boundFragment 1260 (scanCode .rbx .r10 ++ scanCode .rbp .r11) = true ∧
    boundFragment 1474 fillCode = true ∧ boundFragment 1784 selectCycle = true ∧
    boundFragment 1863 release = true := by
  cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

end Crypto.BlsG2Add.X86_64
