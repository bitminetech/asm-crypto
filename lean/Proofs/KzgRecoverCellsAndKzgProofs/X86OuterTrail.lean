import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterNext

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}


inductive Phase where
  | test | lookup | select | root | lead | shift | count | descend | advance

inductive Trail (c : Context) (l : Layout) (v : Input) (u r : Cpu) (ys : List CosetEvals) :
    Phase → Nat → Log → Cpu → Prop where
  | start : Trail c l v u r ys .test 0 [] r
  | test {i xs s tr} : Trail c l v u r ys .test i xs s →
      Path c s tr (run .test s) → Trail c l v u r ys .lookup i (xs ++ tr) (run .test s)
  | lookup {i xs s tr log t} {hi : i < (absent v).size} :
      Trail c l v u r ys .lookup i xs s → Reversed c l v u ys i hi s tr log t →
      Trail c l v u r ys .select i (xs ++ (tr ++ log)) t
  | select {i xs s tr} : Trail c l v u r ys .select i xs s →
      Path c s tr (run .select s) → Trail c l v u r ys .root i (xs ++ tr) (run .select s)
  | root {i xs s tr t} {hi : i < (absent v).size} : Trail c l v u r ys .root i xs s →
      Copy .root c (Short.source l v (key v i hi)).base (area l v .factor).base s tr t →
      Trail c l v u r ys .lead i (xs ++ tr) t
  | lead {i xs s tr} : Trail c l v u r ys .lead i xs s →
      Path c s tr (run .lead s) → Trail c l v u r ys .shift i (xs ++ tr) (run .lead s)
  | shift {i xs s tr t} : Trail c l v u r ys .shift i xs s →
      Copy .lead c (digit l v i).base (digit l v (i+1)).base s tr t →
      Trail c l v u r ys .count i (xs ++ tr) t
  | count {i xs s tr} : Trail c l v u r ys .count i xs s →
      Path c s tr (run .count s) → Trail c l v u r ys .descend i (xs ++ tr) (run .count s)
  | descend {i xs s tr t} {hi : i < (absent v).size} :
      Trail c l v u r ys .descend i xs s →
      Descending.End c l v u s (polynomial v i) (Vanishing.root (key v i hi)) tr t →
      Trail c l v u r ys .advance i (xs ++ tr) t
  | advance {i xs s tr} : Trail c l v u r ys .advance i xs s →
      Path c s tr (run .advance s) → Trail c l v u r ys .test (i+1) (xs ++ tr) (run .advance s)

structure Rights (c : Context) (l : Layout) (v : Input) (u r : Cpu) (ys : List CosetEvals) : Prop where
  test : ∀ {i xs s}, Trail c l v u r ys .test i xs s → Head l v u ys i s →
    s.rip = c.base + 482#64 → i ≤ (absent v).size → Test c s
  lookup : ∀ {i xs s}, Trail c l v u r ys .lookup i xs s → Tested c l v u ys i s →
    i < (absent v).size → Lookup c s
  select : ∀ {i xs s}, Trail c l v u r ys .select i xs s → Access c .select s
  root : ∀ {i xs s}, Trail c l v u r ys .root i xs s → Permit c .root s
  lead : ∀ {i xs s}, Trail c l v u r ys .lead i xs s → Access c .lead s
  shift : ∀ {i xs s}, Trail c l v u r ys .shift i xs s → Permit c .lead s
  count : ∀ {i xs s}, Trail c l v u r ys .count i xs s → Access c .count s
  descend : ∀ {i xs s}, Trail c l v u r ys .descend i xs s → ∀ hi : i < (absent v).size,
    Descending.Rights c l v u s (polynomial v i) (Vanishing.root (key v i hi))
  advance : ∀ {i xs s}, Trail c l v u r ys .advance i xs s →
    s.rip = c.base + 770#64 → Back c s

theorem initial : Trail c l v u r ys .test 0 [] r := .start

#print axioms initial
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
