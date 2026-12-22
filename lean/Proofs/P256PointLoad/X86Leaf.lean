import Proofs.Secp256k1PointDouble.X86Field
namespace Crypto.P256.PointLoad.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.X86_64.LocalReplay (Replay loaded checkFragment fragment_replay DataGrants)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModAdd (Words addLimbs subLimbs selectLimbs selectLimbs_value subtractResidues subtractResidues_value)
open Crypto.P256.ModAdd.X86_64 (readLimbs writeLimbs wordAt)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

export Crypto.Secp256k1.PointDouble.X86_64
  (fieldCode fieldRun FieldEffect LeafOperands add_field_effect sub_field_effect mul_field_effect)

theorem field_checked (op : FieldOp) : checkFragment (Image.field op).bytes 0 (fieldCode op) = true := by
  cases op
  · exact Crypto.Ed25519.ScalarMul.X86_64.image_checked
  · decide +kernel
  · decide +kernel

def leafTrace (op : FieldOp) (s : Cpu) : List Crypto.X86_64.Event :=
  Crypto.X86_64.LocalReplay.observe (fieldCode op) s

theorem field_observed {origin : Val} {s : Cpu} {a : Authority} (op : FieldOp)
    (pc : s.rip = (Image.field op).address origin)
    (image : loaded (Image.field op).bytes ((Image.field op).address origin) s)
    (code : CodeAuthority (Image.field op).bytes ((Image.field op).address origin) a)
    (data : DataGrants a (fieldCode op) s) (live : (fieldRun op s).ms = none) :
    Crypto.X86_64.Linked.LinkedReplay (family origin) a s (leafTrace op s) (fieldRun op s) := by
  obtain ⟨events, path⟩ := fragment_replay (field_checked op) (by simpa using pc) image code data live
  unfold leafTrace
  rw [← path.observes]
  exact field_linked path

theorem field_replay {origin : Val} {s : Cpu} {a : Authority} (op : FieldOp)
    (pc : s.rip = (Image.field op).address origin)
    (image : loaded (Image.field op).bytes ((Image.field op).address origin) s)
    (code : CodeAuthority (Image.field op).bytes ((Image.field op).address origin) a)
    (data : DataGrants a (fieldCode op) s) (live : (fieldRun op s).ms = none) :
    ∃ events, Crypto.X86_64.Linked.LinkedReplay (family origin) a s events (fieldRun op s) :=
  ⟨_, field_observed op pc image code data live⟩

end Crypto.P256.PointLoad.X86_64
