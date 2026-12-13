import Proofs.Ed25519Verify.RISCV64DecodeGeometry
import Proofs.Ed25519Verify.RISCV64StageRun
import Proofs.X25519Invert.RISCV64Platform

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp BorrowedSailTrace nativeInstruction decodeNative CallerText)
open Crypto.Ed25519.Hash.RISCV64 (PlatformRegister)
open Crypto.Keccak256 (DecodedBytes byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

def nativeTarget : NativeOp → Option Reg
  | .core op => op.registerTarget
  | .orImmediate dst .. => some dst

theorem nativeKeeps (s : CPU) (op : NativeOp) (r : Reg) (no : nativeTarget op ≠ some r) :
    (op.step s).reg r = s.reg r := by
  cases op with
  | core op => exact op.keeps_register s r no
  | orImmediate dst src imm =>
    have ne : r ≠ dst := fun h => no (by rw [h]; rfl)
    by_cases zero : r = 0#5
    · subst r; rfl
    · simp [NativeOp.step, Crypto.RISCV64.reg_put, ne, zero]

theorem polyAccessHead (op : Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    (op.accesses s).head? = some (.fetch s.pc op.width) := by
  cases op with
  | mul | sltu => rfl
  | core op => cases op <;> rfl

theorem nativeAccessHead (op : NativeOp) (s : CPU) :
    (op.accesses s).head? = some (.fetch s.pc op.width) := by
  cases op with
  | orImmediate => rfl
  | core op =>
    cases op with
    | shiftRight => rfl
    | core op =>
      cases op with
      | core op => exact polyAccessHead op s
      | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl

structure PlatformSite (scope : BorrowScope) (root : CPU) (pc : Addr) where
  image : List (Array UInt8)
  base : Addr
  count : Nat
  text : CallerText image base count root
  offset : Nat
  op : NativeOp
  position : pc = base + BitVec.ofNat 64 offset
  parcel : DecodedBytes decodeNative NativeOp.width image 0 offset op
  hold : ∀ p, (⟨base, count⟩ : Region).Contains p → scope.protected p
  fixed : ∀ p, (⟨base, count⟩ : Region).Contains p → ¬scope.exclusive p
  decoded : ∀ m : Machine, DecodeProfile m →
    ChunkImageDecodeAt nativeInstruction decodeNative image m parcel.before.length
  safe : ∀ r, PlatformRegister r → nativeTarget op ≠ some r

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem borrowedPlatform {scope : BorrowScope} {root out : CPU} {events : List (List Access)}
    (path : BorrowedSailTrace scope.protected root events out)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    (sites : ∀ e ∈ events, ∀ p w, e.head? = some (.fetch p w) → Nonempty (PlatformSite scope root p))
    (m : Machine) (profile : DecodeProfile m) : KeepsPlatform root out := by
  induction path with
  | nil => exact fun _ _ => rfl
  | @step s out op rest source tail ih =>
    have first := nativeAccessHead op s
    obtain ⟨site⟩ := sites _ List.mem_cons_self _ _ first
    obtain ⟨n, ast, decode, project⟩ :=
      certified_chunk_fetched site.parcel site.text.loaded site.position (site.decoded m profile)
    obtain ⟨actual, parsed, selected⟩ := source.decoded m profile
    have same := Prod.mk.inj (Option.some.inj (parsed.symm.trans decode))
    have match' : actual = ast := by cases same.2; rfl
    rw [same.1, match', project] at selected
    have opEq : site.op = op := Option.some.inj selected
    have allowed := rights _ List.mem_cons_self
    have kept (p : Addr) (hold : ¬scope.exclusive p) :=
      Crypto.Ed25519.FePow.RISCV64.native_frame scope s op allowed p hold
    have nextSites (e : List Access) (member : e ∈ rest) (p : Addr) (w : Nat)
        (head : e.head? = some (.fetch p w)) : Nonempty (PlatformSite scope (op.step s) p) := by
      obtain ⟨z⟩ := sites e (List.mem_cons_of_mem _ member) p w head
      have sameByte (i : Nat) (hi : i < z.count) :=
        kept _ (z.fixed _ (caller_region_contains_offset ⟨z.base, z.count⟩ z.text.ram.noWrap i hi))
      have loaded : CallerText z.image z.base z.count (op.step s) := by
        refine ⟨?_, z.text.ram, ?_, z.text.length⟩
        · intro i hi
          exact (congrArg UInt8.ofBitVec (read8_of_cell _ (sameByte i (hi.trans_le z.text.length)))).trans (z.text.loaded i hi)
        · exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ sameByte).trans z.text.exec
      exact ⟨{ z with text := loaded }⟩
    have result := ih (fun e he a ha => rights e (List.mem_cons_of_mem _ he) a ha) nextSites
    intro r h
    exact (result r h).trans (nativeKeeps s op r (opEq ▸ site.safe r h))

end Crypto.Ed25519.Verify.RISCV64
