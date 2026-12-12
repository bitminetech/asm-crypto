import Proofs.Ed25519Hash.ARM64PrefixCopy
import Proofs.Ed25519Hash.ARM64Calls
import Proofs.Ed25519Hash.ARM64ChildRegisterFrame
import Proofs.AES128CTR.ARM64Registers
import Proofs.SHA512Blocks.ARM64OrdinaryResult

namespace Crypto.Ed25519.Hash.ARM64

open Arm64
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame nativeSaved)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)

def kept (r : Nat) : Bool := decide (21 ≤ r ∧ r ≤ 28)

def Unspilled (s t : State) : Prop := ∀ i : Fin 12, 4 ≤ i.val →
  t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

theorem Unspilled.trans {a b c : State} (x : Unspilled a b) (y : Unspilled b c) : Unspilled a c :=
  fun i h => (y i h).trans (x i h)

theorem OrdinaryABI.unspilled {s t : State} (h : OrdinaryABI s t) : Unspilled s t :=
  fun i _ => h.saved i

private theorem inGprs (i : Fin 12) (atLeast : 4 ≤ i.val) :
    (BitVec.ofNat 5 (17 + i.val)).toNat = 17 + i.val := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := i.isLt
  omega

private theorem isGpr (i : Fin 12) (atLeast : 4 ≤ i.val) : savedRegister i.val = .gpr (BitVec.ofNat 5 (17 + i.val)) := by
  simp [savedRegister, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]

theorem nativeFrame_unspilled {s out : State} (frame : RegisterFrame nativeSaved s out) : Unspilled s out := by
  intro i hi
  rw [isGpr i hi]
  apply frame.regs
  simp only [nativeSaved, decide_eq_true_eq, inGprs i hi]
  have := i.isLt
  omega

private theorem localFrame_unspilled {s out : State} (frame : RegisterFrame kept s out) : Unspilled s out := by
  intro i hi
  rw [isGpr i hi]
  apply frame.regs
  simp only [kept, decide_eq_true_eq, inGprs i hi]
  have := i.isLt
  omega

theorem enter_unspilled (s : State) : Unspilled s (runDecoded wrapperEnter s) :=
  localFrame_unspilled (decoded_register_frame _ _ _ (by decide +kernel))

theorem header_unspilled (s : State) : Unspilled s (runDecoded wrapperHeader s) :=
  localFrame_unspilled (decoded_register_frame _ _ _ (by decide +kernel))

theorem return_unspilled (s : State) : Unspilled s (runDecoded wrapperReturn s) :=
  localFrame_unspilled (decoded_register_frame _ _ _ (by decide +kernel))

theorem copy_unspilled (s : State) (n : Nat) : Unspilled s (copyPrefix s n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    exact ih.trans (localFrame_unspilled (decoded_register_frame _ _ _ (by decide +kernel)))

private theorem branch_unspilled (s : State) (delta : BitVec 64) :
    Unspilled s (runDecoded [.bl delta] s) := by
  intro i hi
  rw [isGpr i hi]
  have other : BitVec.ofNat 5 (17 + i.val) ≠ 30#5 := by
    intro bad
    have h := congrArg BitVec.toNat bad
    rw [inGprs i hi] at h
    change 17 + i.val = 30 at h
    have := i.isLt
    omega
  simp [runDecoded, execInstWithSvc, State.setPC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, other]

theorem handoff_unspilled (site : HashCall) (p : LinkProfile) (s : State) : Unspilled s (site.enter p s) := by
  have localCheck : site.arguments.all (Crypto.AES128CTR.ARM64.preservesRegisters kept) = true := by
    cases site <;> decide +kernel
  exact (localFrame_unspilled (decoded_register_frame _ _ _ localCheck)).trans
    (branch_unspilled _ (site.displacement p))

theorem handoff_x18 (site : HashCall) (p : LinkProfile) (s : State) :
    (site.enter p s).readReg64 .x18 = s.readReg64 .x18 := by
  refine (branch_x18 _ _).trans ?_
  cases site <;> exact decoded_x18 _ _ (by decide +kernel)

theorem wrapperReturn_x18 (s : State) :
    (runDecoded wrapperReturn s).readReg64 .x18 = s.readReg64 .x18 :=
  decoded_x18 _ _ (by decide +kernel)

theorem copyPrefix_x18 (s : State) (n : Nat) :
    (copyPrefix s n).readReg64 .x18 = s.readReg64 .x18 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (decoded_x18 copyBody _ (by decide +kernel)).trans ih

end Crypto.Ed25519.Hash.ARM64
