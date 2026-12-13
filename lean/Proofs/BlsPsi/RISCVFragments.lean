import Proofs.BlsPsi.RISCVCode
import Proofs.BlsPsi2.RISCVScalar
import Proofs.ModularAdd.RISCVReplay

namespace Crypto.BlsPsi.RISCV64

open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def enter : List Crypto.AES128CTR.RISCV64.Op := (code.drop 0).take 19
def scan : List Crypto.AES128CTR.RISCV64.Op := (code.drop 19).take 5
def mask : List Crypto.AES128CTR.RISCV64.Op := (code.drop 24).take 2
def affine : List Crypto.AES128CTR.RISCV64.Op := (code.drop 26).take 3
def copyXSetup : List Crypto.AES128CTR.RISCV64.Op := (code.drop 29).take 5
def copyX : List Crypto.AES128CTR.RISCV64.Op := (code.drop 34).take 6
def negX : List Crypto.AES128CTR.RISCV64.Op := (code.drop 40).take 3
def mulX : List Crypto.AES128CTR.RISCV64.Op := (code.drop 43).take 4
def copyYSetup : List Crypto.AES128CTR.RISCV64.Op := (code.drop 47).take 3
def copyY : List Crypto.AES128CTR.RISCV64.Op := (code.drop 50).take 6
def negY : List Crypto.AES128CTR.RISCV64.Op := (code.drop 56).take 3
def mulY : List Crypto.AES128CTR.RISCV64.Op := (code.drop 59).take 4
def oneSetup : List Crypto.AES128CTR.RISCV64.Op := (code.drop 63).take 5
def copyOne : List Crypto.AES128CTR.RISCV64.Op := (code.drop 68).take 6
def zeroSetup : List Crypto.AES128CTR.RISCV64.Op := (code.drop 74).take 2
def zeroWord : List Crypto.AES128CTR.RISCV64.Op := (code.drop 76).take 4
def selectSetup : List Crypto.AES128CTR.RISCV64.Op := (code.drop 80).take 5
def selectWord : List Crypto.AES128CTR.RISCV64.Op := (code.drop 85).take 11
def leave : List Crypto.AES128CTR.RISCV64.Op := (code.drop 96).take 16

theorem enter_checked : checkFragment riscvInstructions 0 enter = true := by decide +kernel
theorem scan_checked : checkFragment riscvInstructions 40 scan = true := by decide +kernel
theorem mask_checked : checkFragment riscvInstructions 56 mask = true := by decide +kernel
theorem affine_checked : checkFragment riscvInstructions 64 affine = true := by decide +kernel
theorem copyXSetup_checked : checkFragment riscvInstructions 72 copyXSetup = true := by decide +kernel
theorem copyX_checked : checkFragment riscvInstructions 88 copyX = true := by decide +kernel
theorem negX_checked : checkFragment riscvInstructions 106 negX = true := by decide +kernel
theorem mulX_checked : checkFragment riscvInstructions 114 mulX = true := by decide +kernel
theorem copyYSetup_checked : checkFragment riscvInstructions 124 copyYSetup = true := by decide +kernel
theorem copyY_checked : checkFragment riscvInstructions 134 copyY = true := by decide +kernel
theorem negY_checked : checkFragment riscvInstructions 152 negY = true := by decide +kernel
theorem mulY_checked : checkFragment riscvInstructions 160 mulY = true := by decide +kernel
theorem oneSetup_checked : checkFragment riscvInstructions 172 oneSetup = true := by decide +kernel
theorem copyOne_checked : checkFragment riscvInstructions 190 copyOne = true := by decide +kernel
theorem zeroSetup_checked : checkFragment riscvInstructions 208 zeroSetup = true := by decide +kernel
theorem zeroWord_checked : checkFragment riscvInstructions 214 zeroWord = true := by decide +kernel
theorem selectSetup_checked : checkFragment riscvInstructions 226 selectSetup = true := by decide +kernel
theorem selectWord_checked : checkFragment riscvInstructions 238 selectWord = true := by decide +kernel
theorem leave_checked : checkFragment riscvInstructions 262 leave = true := by decide +kernel

end Crypto.BlsPsi.RISCV64
