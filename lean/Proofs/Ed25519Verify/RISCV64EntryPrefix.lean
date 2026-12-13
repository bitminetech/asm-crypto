import Proofs.Ed25519Verify.RISCV64DecodePair
import Proofs.Ed25519Sign.RISCV64RootStage
import Proofs.Ed25519Hash.RISCV64ChildRegisterFrame

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment observed)
open Crypto.Ed25519.Sign.RISCV64 (stackFlow)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restricted_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Ed25519.Hash.RISCV64 (PlatformRegister static_register)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath savedBase)

structure DecodeEntry (base : Addr) (root s : CPU) : Prop where
  atCode : s.pc = base + 0xe90#64
  link : s.reg 1#5 = base + 72#64
  stack : s.reg 2#5 = root.reg 2#5 - 720#64
  key : s.reg 10#5 = root.reg 10#5
  output : s.reg 11#5 = s.reg 2#5
  keepKey : s.reg 8#5 = root.reg 10#5
  keepMessage : s.reg 9#5 = root.reg 11#5
  keepSignature : s.reg 18#5 = root.reg 12#5
  keepFlag : s.reg 19#5 = root.reg 13#5
  platform : ∀ r, PlatformRegister r → s.reg r = root.reg r

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3800000 in
theorem entry_prefix {base scope text root}
    (q : CallerInput base scope root text)
    (readonly : ∀ p, (rootText base).Contains p → ¬scope.exclusive p)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m root) :
    ∃ next mid out, Progress scope env tick m root
      (observePolyCode save root ++ observePolyCode decoderDispatch mid) next out ∧
      DecodeEntry base root out ∧ mid.pc = base + 56#64 ∧
      (∀ p, scope.protected p → out.mem.read8 p = (entered root).mem.read8 p) := by
  obtain ⟨middle, mid, run, mstate, sys, own, mpc, mregs, mbytes⟩ := entry_run q env tick m board state
  have pre : Progress scope env tick m root (observePolyCode save root) middle mid := ⟨run, mstate, sys, own⟩
  have held (i : Nat) (fit : i < extent) : scope.protected (base + BitVec.ofNat 64 i) :=
    q.holds _ (q.wrapper _ (caller_region_contains_offset (rootText base) q.image.ram.noWrap i fit))
  have disc (i : Nat) (fit : i < extent) : ¬scope.exclusive (base + BitVec.ofNat 64 i) :=
    readonly _ (caller_region_contains_offset (rootText base) q.image.ram.noWrap i fit)
  have loaded := text_after pre q.image held disc
  have pc : mid.pc = base + 56#64 := by rw [mpc, entered_pc, q.pc]
  have even : mid.pc.toNat % 2 = 0 := by
    rw [pc]
    exact even_add (by have := q.aligned; omega) 56 (by decide)
  have dispatch := decoder_dispatch_replay (clipText loaded held) pc even (restricted_scope scope mid.mem)
  obtain ⟨next, out, body, ostate, osys, oown, opc, oregs, obytes⟩ :=
    replayResolved dispatch env (tick + (observePolyCode save root).length) middle (board.of_system sys) mstate
  have abi := decoder_entry base mid pc
  have registers (r : Crypto.RISCV64.Reg) : out.reg r = (decoderEntry mid).reg r := by
    simp only [CPU.reg, oregs, decoderEntry]
  have savedRegs : mid.regs = (root.put 2#5 (root.reg 2#5 - 720#64)).regs := mregs.trans (entry_effect root).1
  have unchanged (r : Crypto.RISCV64.Reg) (h : r ≠ 2#5) : mid.reg r = root.reg r := by
    have hs : mid.reg r = (root.put 2#5 (root.reg 2#5 - 720#64)).reg r := by simp only [CPU.reg, savedRegs]
    rw [hs, Crypto.RISCV64.reg_put, if_neg h]
    by_cases zero : r = 0
    · subst r
      exact (Crypto.RISCV64.reg_zero root).symm
    · simp only [zero, if_false]
  have sp : mid.reg 2#5 = root.reg 2#5 - 720#64 := by
    have hs : mid.reg 2#5 = (root.put 2#5 (root.reg 2#5 - 720#64)).reg 2#5 := by simp only [CPU.reg, savedRegs]
    rw [hs]
    simp
  refine ⟨next, mid, out, pre.append ⟨body, ostate, osys, oown⟩, ?_, pc, ?_⟩
  · refine ⟨opc.trans abi.pc, (registers _).trans abi.link, (registers _).trans (abi.stack.trans sp),
      (registers _).trans (abi.key.trans (unchanged _ (by decide))),
      (registers _).trans (abi.output.trans (abi.stack.symm.trans (registers _).symm)),
      (registers _).trans (abi.keepKey.trans (unchanged _ (by decide))),
      (registers _).trans (abi.keepMessage.trans (unchanged _ (by decide))),
      (registers _).trans (abi.keepSignature.trans (unchanged _ (by decide))),
      (registers _).trans (abi.keepFlag.trans (unchanged _ (by decide))), ?_⟩
    intro r special
    refine (registers _).trans ((static_register decoderDispatch mid r special (by decide +kernel) (by decide +kernel)).trans
      (unchanged _ ?_))
    rcases special with rfl | rfl <;> decide +kernel
  · intro p owner
    exact (obytes p owner).trans ((congrArg (fun ram : Arm64.Memory => ram.read8 p) abi.memory).trans (mbytes p owner))

theorem entry_trace_matches {root other mid mid' : CPU}
    (entryPC : root.pc = other.pc) (sp : root.reg 2#5 = other.reg 2#5)
    (midPC : mid.pc = mid'.pc) :
    observePolyCode save root ++ observePolyCode decoderDispatch mid =
      observePolyCode save other ++ observePolyCode decoderDispatch mid' := by
  have old := observed (stackFlow entryPC sp) (show (publicPath save [0, 2]).isSome = true by decide +kernel)
  have stage : PublicFlow [] mid mid' := ⟨midPC, by simp⟩
  have new := observed stage (show (publicPath decoderDispatch []).isSome = true by decide +kernel)
  rw [old, new]

end Crypto.Ed25519.Verify.RISCV64
