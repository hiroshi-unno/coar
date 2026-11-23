; ModuleID = 'join_orders_true.c'
source_filename = "join_orders_true.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @set(ptr noundef %0) #0 !dbg !15 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !20, !DIExpression(), !21)
  store i32 1, ptr @x, align 4, !dbg !22
  ret ptr null, !dbg !23
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !24 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !27, !DIExpression(), !31)
  %3 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @set, ptr noundef null) #3, !dbg !32
  %4 = load i32, ptr %2, align 4, !dbg !33
  %5 = call i32 @pthread_join(i32 noundef %4, ptr noundef null), !dbg !34
  %6 = load i32, ptr @x, align 4, !dbg !35
  %7 = icmp ne i32 %6, 1, !dbg !37
  br i1 %7, label %8, label %9, !dbg !38

8:                                                ; preds = %0
  call void @reach_error(), !dbg !39
  br label %9, !dbg !39

9:                                                ; preds = %8, %0
  ret i32 0, !dbg !40
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i32 noundef, ptr noundef) #2

declare void @reach_error() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 4, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (6ubuntu3)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "join_orders_true.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "2a3b9e09313bc27f315bcf75c9311fa6")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 1, !"NumRegisterParameters", i32 0}
!7 = !{i32 7, !"Dwarf Version", i32 5}
!8 = !{i32 2, !"Debug Info Version", i32 3}
!9 = !{i32 1, !"wchar_size", i32 4}
!10 = !{i32 8, !"PIC Level", i32 2}
!11 = !{i32 7, !"PIE Level", i32 2}
!12 = !{i32 7, !"uwtable", i32 2}
!13 = !{i32 7, !"frame-pointer", i32 2}
!14 = !{!"Ubuntu clang version 19.1.7 (6ubuntu3)"}
!15 = distinct !DISubprogram(name: "set", scope: !3, file: !3, line: 5, type: !16, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!16 = !DISubroutineType(types: !17)
!17 = !{!18, !18}
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!19 = !{}
!20 = !DILocalVariable(name: "a", arg: 1, scope: !15, file: !3, line: 5, type: !18)
!21 = !DILocation(line: 5, column: 17, scope: !15)
!22 = !DILocation(line: 5, column: 24, scope: !15)
!23 = !DILocation(line: 5, column: 29, scope: !15)
!24 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 6, type: !25, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!25 = !DISubroutineType(types: !26)
!26 = !{!5}
!27 = !DILocalVariable(name: "t", scope: !24, file: !3, line: 7, type: !28)
!28 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !29, line: 27, baseType: !30)
!29 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8e06fe5d0f3f3d4ee6a7a8929dd2b809")
!30 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!31 = !DILocation(line: 7, column: 13, scope: !24)
!32 = !DILocation(line: 8, column: 3, scope: !24)
!33 = !DILocation(line: 9, column: 16, scope: !24)
!34 = !DILocation(line: 9, column: 3, scope: !24)
!35 = !DILocation(line: 10, column: 7, scope: !36)
!36 = distinct !DILexicalBlock(scope: !24, file: !3, line: 10, column: 7)
!37 = !DILocation(line: 10, column: 9, scope: !36)
!38 = !DILocation(line: 10, column: 7, scope: !24)
!39 = !DILocation(line: 10, column: 15, scope: !36)
!40 = !DILocation(line: 11, column: 3, scope: !24)
