import Proofs.SHA512Update.ARM64Tail
import Proofs.SHA512Update.ARM64UnalignedControl

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay LinkedPath)
open Crypto.SHA512Blocks.ARM64.Caller (linkLocal UpdateTailGrants updateReturned)

private theorem check_loop : checkStraightLine program 240 unalignedCheck = true := by decide +kernel

theorem unaligned_tail_route {base : Word} {s : Arm64.State}
    (pc : s.pc = base + 240#64) (live : s.status = .Running)
    (text : (program base).CodeLoaded s.mem) (short : (s.readReg64 .x21).toNat < 128) :
    let t := runDecoded unalignedCheck s
    LinkedPath s t ∧ t.pc = base + 180#64 ∧ t.status = .Running ∧ (program base).CodeLoaded t.mem := by
  let t := runDecoded unalignedCheck s
  obtain ⟨pos, _, _, _, status⟩ := unalignedCheck_effect s
  have ready : t.status = .Running := status.trans live
  obtain ⟨_, tested⟩ := fragment_replay check_loop pc text ready
  have phase := LinkedReplay.from tested (linkLocal (checkStraightLine_permitted check_loop))
  have site : t.pc = base + 180#64 := by
    rw [pos, if_pos short, pc, BitVec.add_assoc]
    rfl
  exact ⟨⟨_, phase⟩, site, ready, phase.keepsCode text⟩

theorem unaligned_tail_returns {base : Word} {entry s : Arm64.State} {n : Nat}
    (pc : s.pc = base + 240#64) (live : s.status = .Running)
    (text : (program base).CodeLoaded s.mem) (original : entry.status = .Running)
    (short : (s.readReg64 .x21).toNat < 128)
    (grants : UpdateTailGrants entry (runDecoded unalignedCheck s) n) :
    let out := updateReturned (runDecoded unalignedCheck s) n
    LinkedPath s out ∧ Crypto.SHA512Blocks.ARM64.Caller.OrdinaryABI entry out ∧
      (∀ i : Fin n, out.mem.read8 (s.readReg64 .x19 + 72#64 + BitVec.ofNat 64 i.val) =
        s.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 i.val)) ∧
      (∀ p, n ≤ (p - (s.readReg64 .x19 + 72#64)).toNat → out.mem.cells p = s.mem.cells p) := by
  let t := runDecoded unalignedCheck s
  obtain ⟨_, memory, regs, stack, _⟩ := unalignedCheck_effect s
  obtain ⟨path, site, ready, loaded⟩ := unaligned_tail_route pc live text short
  have finish := tail_returns grants site loaded ready original
  have register (r : Arm64.Reg) : t.readReg64 r = s.readReg64 r := by
    unfold Arm64.State.readReg64
    rw [regs, stack]
  refine ⟨path.trans finish.path, finish.abi, ?_, ?_⟩
  · intro i
    have copied := finish.bytes i
    rw [register .x19, register .x20, memory] at copied
    exact copied
  · intro p outside
    have kept := finish.outside p
    rw [register .x19, memory] at kept
    exact kept outside

end Crypto.SHA512Update.ARM64
