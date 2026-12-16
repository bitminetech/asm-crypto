import Proofs.KzgBatchInverse.RISCVEntryTrace
import Proofs.KzgFft.RISCVReserve

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : CPU}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

variable {d : Context}

open Crypto.Kzg.BatchInverse.RISCV64 (save_effect)

theorem args_public (pc : s.pc = t.pc) (size : s.reg 11#5 = t.reg 11#5) (inv : s.reg 13#5 = t.reg 13#5) :
    observations pointers s = observations pointers t := by
  simp (config := {decide := true}) [pointers,setupOps,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.write,
    Crypto.RISCV64.Width.store,CPU.reg] at size inv ⊢
  simp [pc,size,inv]

theorem embedded_observations (xs : List Crypto.X25519.Invert.RISCV64.Op) (ys : List Op) (s : CPU) :
    observations (xs.map Op.core ++ ys) s = Crypto.X25519.Invert.RISCV64.observations xs s ++
      observations ys (Crypto.X25519.Invert.RISCV64.execute xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact congrArg (a.accesses s :: ·) (ih (a.step s))

theorem obs_length (xs : List Op) (s : CPU) : (observations xs s).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact congrArg (· + 1) (ih (a.step s))

theorem entry_split (s : CPU) : observations setup s =
    Crypto.X25519.Invert.RISCV64.observations BatchInverse.RISCV64.saveCode s ++
      observations pointers (BatchInverse.RISCV64.saved s) := by
  have eq : saveCode = BatchInverse.RISCV64.saveCode.map Op.core := by decide +kernel
  rw [capture_bytes,eq,embedded_observations]
  rfl

theorem entry_public (same : Public c d) (h : Ready c c.entry) (g : Ready d d.entry)
    (ls : Live c.entry) (lt : Live d.entry) :
    entryEvents c = entryEvents d ∧ (entryEvents c).length ≤ 24 := by
  have pc : c.entry.pc = d.entry.pc := same.base
  have sp : c.entry.reg 2#5 = d.entry.reg 2#5 := congrArg Stack.top same.stack
  unfold entryEvents
  constructor
  · rw [entry_split,entry_split,BatchInverse.RISCV64.save_public pc sp]
    apply congrArg (Crypto.X25519.Invert.RISCV64.observations BatchInverse.RISCV64.saveCode d.entry ++ ·)
    have a := save_effect c.entry
    have b := save_effect d.entry
    apply args_public
    · rw [a.pc,b.pc,pc]
    · rw [a.output,b.output];exact congrArg Request.count same.req
    · rw [a.dest,b.dest];exact congrArg Request.flag same.req
  · rw [obs_length,setup_bytes];decide +kernel

#print axioms entry_public
end Crypto.Kzg.Fft.RISCV64
