import Proofs.Secp256k1Sign.RISCVMacEnd
import Proofs.Secp256k1Sign.MacText

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op observations DataGrants)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000


attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32


attribute [local irreducible] runOps observations

variable {base j s c events o}

theorem MacCore.parent_text (h : MacCore base j s c events o)
    (away : MacClear (s.reg 2) base (Crypto.Keccak256.byteLength SignImage.RISCV64.instructions)) :
    Loaded (program base) o.mem ∧ CodeGrants SignImage.RISCV64.instructions base o := by
  have same := mac_text h.child.upper h.output away
  refine ⟨⟨?_,?_⟩,h.front.exec.align,?_⟩
  · intro image i hi
    have word : o.mem.read8 (base + BitVec.ofNat 64 i) = s.mem.read8 (base + BitVec.ofNat 64 i) := by
      unfold Arm64.Memory.read8
      rw [same i hi]
    exact (congrArg UInt8.ofBitVec word).trans (h.front.code.bytes image i hi)
  · intro image i hi
    have cell : o.mem.cells ((program base).address image + BitVec.ofNat 64 i) =
        s.mem.cells ((program base).address image + BitVec.ofNat 64 i) := same i hi
    simpa only [Arm64.Memory.perm,cell] using h.front.code.readOnly image i hi
  · rw [Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ same]
    exact h.front.exec.executable

theorem MacCore.resume (h : MacCore base j s c events o)
    (away : MacClear (s.reg 2) base (Crypto.Keccak256.byteLength SignImage.RISCV64.instructions)) :
    Replay (program base) o (observations (saveTag (replacesKey j)) o) (macEnd j o) :=
  save_tag_replay j h.pc (h.parent_text away).1 (h.parent_text away).2
    h.tag_access.1 h.tag_access.2

inductive MacPath (base : Addr) (j : MacIndex) (s : CPU) (c : Mac) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {events o} (core : MacCore base j s c events o)
      (start : Replay (program base) s (launchEvents j s) (macEntry j s))
      (finish : Replay (program base) o (observations (saveTag (replacesKey j)) o) (macEnd j o)) :
    MacPath base j s c (macEvents j s events o) (macEnd j o)

theorem mac_path (h : LaunchAccess base j s)
    (env : MacEnvironment (base + destination .mac) (s.reg 2) (macEntry j s))
    {k v tail : ByteArray} (req : RequestReady (macKind j) s.mem (s.reg 2)
      (s.reg 6) (s.reg 5) k v tail)
    (away : MacClear (s.reg 2) base (Crypto.Keccak256.byteLength SignImage.RISCV64.instructions)) :
    ∃ o events, MacPath base j s (request (macKind j) (s.reg 6) k v tail) events o := by
  obtain ⟨o,events,core⟩ := mac_core h env req
  exact ⟨_,_,.run core (launch_replay h) (core.resume away)⟩

theorem MacPath.result {t} (p : MacPath base j s c events t) :
    MacFinished j base s t c := by
  cases p with
  | run h _ _ => exact h.finished

theorem MacPath.public {t d ys u v}
    (p : MacPath base j s c events u)
    (q : MacPath base j t d ys v)
    (same : s.reg 2 = t.reg 2) (sizes : shape c = shape d) : events = ys := by
  cases p with
  | run h _ _ =>
    cases q with
    | run g _ _ => exact mac_events_public h g same sizes

end Crypto.Secp256k1.Sign.RISCV64
