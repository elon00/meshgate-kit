import LeanVerify.Correctness
namespace LeanVerify
def meshgate_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (meshgate_kitMint meshgate_kitInit 2 (2 * meshgate_kitUnitCostWei)).isSome = true := by decide
example : meshgate_kitMint { meshgate_kitInit with locked := 2 } 1 meshgate_kitUnitCostWei = none := by decide
example : meshgate_kitAcceptOwner meshgate_kitInit 0 = none := by decide
end LeanVerify
