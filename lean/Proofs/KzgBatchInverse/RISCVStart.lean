import Proofs.KzgBatchInverse.RISCVReserve

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)



def Live (s : CPU) := True

structure Begun (c : Context) (s : CPU) : Prop where
  live : Live s
  stack : s.reg 2#5 = c.frame.low
  dest : s.reg 9#5 = c.req.dest.base
  source : s.reg 18#5 = c.req.source.base
  count : s.reg 19#5 = BitVec.ofNat 64 c.req.count
  pc : s.pc = c.base + 36#64
  memory : view s = savedMemory c.entry

variable {c : Context} {s t : CPU}

theorem setup_ok (entry : CPU) : checkFragment (imagesAt entry) .main 36 setup = true := by
  change checkFragment (Crypto.RISCV64.Linked.Images.mk (Image := Part) (fun _ => Image.riscvInstructions)
    (fun _ => 0) (fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk)) .main 36 setup = true
  decide +kernel

theorem Initialized.begun (h : Ready c c.entry) (e : Initialized c.entry s) : Begun c s := by
  have cnt := Layout.length_read (c := c) h.layout
  change (saved c.entry).mem.read64 (c.entry.reg 11) = _ at cnt
  exact ⟨trivial,e.stack,e.dest,e.source,e.count.trans cnt,e.pc,e.memory⟩

theorem Ready.beginning (h : Ready c c.entry) (_live : Live c.entry) :
    Begun c (reserved c.entry) := by
  rw [reserved,capture]
  exact (initial_effect c.entry).begun h

theorem Ready.reserve (h : Ready c c.entry) (live : Live c.entry) :
    c.Path c.entry (observations capture c.entry) (reserved c.entry) ∧
    Active c (reserved c.entry) ∧ Begun c (reserved c.entry) := by
  have b := h.beginning live
  have path : c.Path c.entry (observations capture c.entry) (reserved c.entry) :=
    embed_main (fragment_replay (capture_ok c.entry) (by simp [imagesAt]) h.main h.exec h.captureRights)
  have away : Outside c.frame.area (view c.entry) (view (reserved c.entry)) := by
    rw [b.memory];exact saved_outside c.entry h.layout.good
  refine ⟨path,⟨h.next path (.stack away),?_⟩,b⟩
  intro p _
  exact congrArg (fun m : Arm64.Memory => m.cells p) b.memory

end Crypto.Kzg.BatchInverse.RISCV64
